#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Klimatfokus Arkivlås
====================
Kopierar mappen Klimatfokus/Arkiv (från Google Drive för datorn) till Backblaze B2
och låser varje fil i läget "compliance". En låst fil kan INTE raderas eller skrivas
över av någon – inte ens av dig eller Backblaze – förrän låstiden gått ut.

Låstid: till 31 december, (årsmappens år + 7). Det täcker bokföringslagen (7 år)
och F-gasreglerna (5 år).

Bara Pythons standardbibliotek används – inget behöver installeras.

Kom igång (en gång):
  python3 klimatfokus_arkivlas.py --setup       frågar efter nycklar och mapp
  python3 klimatfokus_arkivlas.py --prova       laddar upp en testfil låst i 1 dag och visar att den inte går att radera
  python3 klimatfokus_arkivlas.py               kör en gång (laddar upp nya/ändrade filer)
  python3 klimatfokus_arkivlas.py --installera  kör automatiskt varje timme (macOS)
  python3 klimatfokus_arkivlas.py --avinstallera
  python3 klimatfokus_arkivlas.py --status      visar vad som är låst
"""
import argparse
import base64
import datetime as dt
import getpass
import glob
import hashlib
import json
import os
import re
import ssl
import subprocess
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request

VERSION = '1.0'
HOME = os.path.expanduser('~')
CONF = os.path.join(HOME, '.klimatfokus_arkivlas.json')
STATE = os.path.join(HOME, '.klimatfokus_arkivlas_state.json')
REPORT = os.path.join(HOME, 'Klimatfokus-arkivlas-rapport.txt')
PLIST = os.path.join(HOME, 'Library', 'LaunchAgents', 'se.klimatfokus.arkivlas.plist')
B2_AUTH = os.environ.get('KF_B2_AUTH', 'https://api.backblazeb2.com/b2api/v3/b2_authorize_account')
RET_YEARS = 7
SKIP = re.compile(r'(^\.|^~\$|\.tmp$|^Icon\r?$|\.DS_Store$|desktop\.ini$)', re.I)
UA = 'KlimatfokusArkivlas/' + VERSION


def log(msg):
    line = '%s  %s' % (dt.datetime.now().strftime('%Y-%m-%d %H:%M:%S'), msg)
    print(line, flush=True)
    try:
        with open(REPORT, 'a', encoding='utf-8') as f:
            f.write(line + '\n')
    except OSError:
        pass


def load(path, default):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def save(path, obj, private=False):
    tmp = path + '.tmp'
    with open(tmp, 'w', encoding='utf-8') as f:
        json.dump(obj, f, ensure_ascii=False, indent=1)
    if private:
        os.chmod(tmp, 0o600)
    os.replace(tmp, path)


# ------------------------------------------------------------------ B2
class B2Fel(Exception):
    pass


def _ctx():
    return ssl.create_default_context()


def _req(url, data=None, headers=None, method=None, timeout=60):
    h = {'User-Agent': UA}
    h.update(headers or {})
    req = urllib.request.Request(url, data=data, headers=h, method=method)
    try:
        r = urllib.request.urlopen(req, timeout=timeout, context=_ctx())
        return r.status, json.loads(r.read().decode('utf-8') or '{}')
    except urllib.error.HTTPError as e:
        try:
            body = json.loads(e.read().decode('utf-8') or '{}')
        except ValueError:
            body = {}
        return e.code, body
    except urllib.error.URLError as e:
        if 'CERTIFICATE_VERIFY_FAILED' in str(e):
            raise B2Fel('Certifikatfel. Kör "Install Certificates.command" i mappen Program/Python 3.x och försök igen.')
        raise B2Fel('Ingen kontakt med Backblaze: %s' % e)


class B2:
    def __init__(self, key_id, app_key, bucket):
        self.key_id, self.app_key, self.bucket_name = key_id, app_key, bucket
        self.api = self.tok = self.bucket_id = self.account = None
        self.up_url = self.up_tok = None

    def auth(self):
        basic = base64.b64encode(('%s:%s' % (self.key_id, self.app_key)).encode()).decode()
        st, j = _req(B2_AUTH, headers={'Authorization': 'Basic ' + basic})
        if st != 200:
            raise B2Fel('Backblaze godkände inte nyckeln (%s %s)' % (st, j.get('message', '')))
        self.tok = j['authorizationToken']
        self.account = j['accountId']
        sapi = (j.get('apiInfo') or {}).get('storageApi') or {}
        self.api = sapi.get('apiUrl') or j.get('apiUrl')
        caps = set(sapi.get('capabilities') or j.get('allowed', {}).get('capabilities') or [])
        need = {'writeFiles', 'writeFileRetentions', 'listFiles'}
        miss = need - caps
        if caps and miss:
            raise B2Fel('Nyckeln saknar behörighet: %s. Skapa en ny Application Key med läs- och skrivrätt till bucketen.' % ', '.join(sorted(miss)))
        st, b = self.call('b2_list_buckets', {'accountId': self.account, 'bucketName': self.bucket_name})
        bl = b.get('buckets') or []
        if st != 200 or not bl:
            raise B2Fel('Hittar inte bucketen "%s" (%s)' % (self.bucket_name, b.get('message', st)))
        bk = bl[0]
        self.bucket_id = bk['bucketId']
        flc = bk.get('fileLockConfiguration') or {}
        val = flc.get('value') or {}
        if flc.get('isClientAuthorizedToRead') is not False and not val.get('isFileLockEnabled'):
            raise B2Fel('Bucketen "%s" har inte Object Lock påslaget. Skapa en ny bucket och välj "Object Lock: Enable".' % self.bucket_name)
        self.up_url = None

    def call(self, name, body):
        return _req('%s/b2api/v3/%s' % (self.api, name), data=json.dumps(body).encode(),
                    headers={'Authorization': self.tok, 'Content-Type': 'application/json'})

    def _upload_url(self):
        st, j = self.call('b2_get_upload_url', {'bucketId': self.bucket_id})
        if st != 200:
            raise B2Fel('Fick ingen uppladdningsadress (%s)' % j.get('message', st))
        self.up_url, self.up_tok = j['uploadUrl'], j['authorizationToken']

    def upload(self, name, data, sha1, until_ms, mtime_ms):
        for attempt in range(5):
            if not self.up_url:
                self._upload_url()
            h = {'Authorization': self.up_tok,
                 'X-Bz-File-Name': urllib.parse.quote(name, safe='/'),
                 'Content-Type': 'b2/x-auto',
                 'X-Bz-Content-Sha1': sha1,
                 'Content-Length': str(len(data)),
                 'X-Bz-File-Retention-Mode': 'compliance',
                 'X-Bz-File-Retention-Retain-Until-Timestamp': str(until_ms),
                 'X-Bz-Info-src_last_modified_millis': str(mtime_ms)}
            st, j = _req(self.up_url, data=data, headers=h, method='POST', timeout=300)
            if st == 200:
                frr = j.get('fileRetention') or {}
                fr = frr.get('value') or {}
                if frr.get('isClientAuthorizedToRead') is not False and fr.get('mode') != 'compliance':
                    raise B2Fel('Filen laddades upp men blev INTE låst (kontrollera att Object Lock är på och att nyckeln har writeFileRetentions)')
                return j
            if st == 401 and j.get('code') == 'expired_auth_token':
                self.auth()
            self.up_url = None
            if st in (400, 403) and j.get('code') not in ('bad_auth_token', 'expired_auth_token'):
                raise B2Fel('Uppladdningen nekades: %s' % j.get('message', st))
            time.sleep(2 ** attempt)
        raise B2Fel('Uppladdningen misslyckades efter flera försök')

    def try_delete(self, name, file_id):
        return self.call('b2_delete_file_version', {'fileName': name, 'fileId': file_id})


# ------------------------------------------------------------------ hjälp
def find_drive_arkiv():
    pats = [os.path.join(HOME, 'Library', 'CloudStorage', 'GoogleDrive-*', '*', 'Klimatfokus', 'Arkiv'),
            os.path.join(HOME, 'Google Drive', '*', 'Klimatfokus', 'Arkiv'),
            os.path.join(HOME, 'Google Drive', 'Klimatfokus', 'Arkiv'),
            '/Volumes/GoogleDrive/*/Klimatfokus/Arkiv']
    out = []
    for p in pats:
        out += [x for x in glob.glob(p) if os.path.isdir(x)]
    return out


def until_for(rel):
    """31 dec (årsmapp + 7). Saknas årsmapp: i år + 7."""
    m = re.match(r'(\d{4})(/|$)', rel)
    y = int(m.group(1)) if m else dt.date.today().year
    y = max(y, dt.date.today().year - 50)
    d = dt.datetime(y + RET_YEARS, 12, 31, 23, 59, 59, tzinfo=dt.timezone.utc)
    return int(d.timestamp() * 1000), d.date().isoformat()


def sha1_file(path):
    h = hashlib.sha1()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def walk(root):
    for d, dirs, files in os.walk(root):
        dirs[:] = sorted(x for x in dirs if not SKIP.search(x))
        for fn in sorted(files):
            if SKIP.search(fn):
                continue
            p = os.path.join(d, fn)
            rel = unicodedata.normalize('NFC', os.path.relpath(p, root).replace(os.sep, '/'))
            yield p, rel


def conf_or_die():
    c = load(CONF, None)
    if not c or not all(c.get(k) for k in ('keyId', 'appKey', 'bucket', 'mapp')):
        print('Inte inställd ännu. Kör först:  python3 %s --setup' % os.path.basename(__file__))
        sys.exit(2)
    return c


# ------------------------------------------------------------------ kommandon
def cmd_setup():
    print('Klimatfokus Arkivlås %s – inställning\n' % VERSION)
    print('1. Skapa ett konto på backblaze.com (B2 Cloud Storage). De första 10 GB är gratis.')
    print('2. Buckets → Create a Bucket: välj Private och slå på "Object Lock". Region: EU Central (Amsterdam).')
    print('3. Application Keys → Add a New Application Key: välj bara den bucketen, Read and Write.')
    print('   Kopiera keyID och applicationKey – applicationKey visas bara en gång.\n')
    c = load(CONF, {})
    c['keyId'] = input('keyID [%s]: ' % (c.get('keyId') or '')).strip() or c.get('keyId', '')
    ak = getpass.getpass('applicationKey (syns inte när du skriver)%s: ' % (' [behåll]' if c.get('appKey') else ''))
    c['appKey'] = ak.strip() or c.get('appKey', '')
    c['bucket'] = input('Bucketens namn [%s]: ' % (c.get('bucket') or '')).strip() or c.get('bucket', '')
    hit = find_drive_arkiv()
    if hit:
        print('\nHittade Arkiv-mappen:')
        for i, h in enumerate(hit, 1):
            print('  %d. %s' % (i, h))
    sug = c.get('mapp') or (hit[0] if hit else '')
    m = input('Sökväg till Klimatfokus/Arkiv [%s]: ' % sug).strip() or sug
    if m.isdigit() and hit and 1 <= int(m) <= len(hit):
        m = hit[int(m) - 1]
    c['mapp'] = os.path.expanduser(m)
    if not os.path.isdir(c['mapp']):
        print('\nOBS: mappen finns inte (än). Installera "Google Drive för datorn", logga in med samma konto som appen,')
        print('och låt appen synka minst en gång så att Klimatfokus/Arkiv skapas. Kör sedan --setup igen.')
    save(CONF, c, private=True)
    print('\nKontrollerar nyckeln och bucketen …')
    try:
        B2(c['keyId'], c['appKey'], c['bucket']).auth()
        print('✓ Nyckeln fungerar och bucketen har Object Lock.')
        print('\nNästa steg:  python3 %s --prova   (visar att låset fungerar)' % os.path.basename(__file__))
    except B2Fel as e:
        print('✗ ' + str(e))


def cmd_prova():
    c = conf_or_die()
    b = B2(c['keyId'], c['appKey'], c['bucket'])
    b.auth()
    data = ('Testfil från Klimatfokus Arkivlås %s\n' % dt.datetime.now().isoformat()).encode()
    name = '_test/arkivlas-test-%d.txt' % int(time.time())
    until = int((time.time() + 86400) * 1000)
    j = b.upload(name, data, hashlib.sha1(data).hexdigest(), until, int(time.time() * 1000))
    print('✓ Testfil uppladdad och låst i 1 dygn: %s' % name)
    st, r = b.try_delete(name, j['fileId'])
    if st == 200:
        print('✗ VARNING: filen gick att radera – låset fungerar INTE. Kontrollera bucketens Object Lock.')
    else:
        print('✓ Försök att radera nekades (%s). Låset fungerar.' % (r.get('code') or st))
        print('  Testfilen försvinner inte av sig själv – den ligger kvar (några byte, kostar inget).')


def cmd_run(quiet=False):
    c = conf_or_die()
    root = c['mapp']
    if not os.path.isdir(root):
        log('FEL: hittar inte mappen %s (är Google Drive för datorn igång?)' % root)
        return 1
    st = load(STATE, {'filer': {}})
    files = st.setdefault('filer', {})
    todo, seen = [], set()
    for p, rel in walk(root):
        seen.add(rel)
        try:
            s = os.stat(p)
        except OSError:
            continue
        rec = files.get(rel)
        if rec and rec.get('size') == s.st_size and abs(rec.get('mtime', 0) - s.st_mtime) < 1:
            continue
        todo.append((p, rel, s))
    gone = [r for r in files if r not in seen and not files[r].get('saknas')]
    if not todo and not gone:
        if not quiet:
            log('Inget nytt. %d filer låsta.' % len(files))
        return 0
    b = B2(c['keyId'], c['appKey'], c['bucket'])
    b.auth()
    up = chg = err = 0
    for p, rel, s in todo:
        try:
            with open(p, 'rb') as f:
                data = f.read()
        except OSError as e:
            log('FEL: kunde inte läsa %s (%s)' % (rel, e))
            err += 1
            continue
        sha1 = hashlib.sha1(data).hexdigest()
        rec = files.get(rel)
        if rec and rec.get('sha1') == sha1:
            rec.update(size=s.st_size, mtime=s.st_mtime)
            continue
        until_ms, until = until_for(rel)
        try:
            j = b.upload(rel, data, sha1, until_ms, int(s.st_mtime * 1000))
        except B2Fel as e:
            log('FEL: %s – %s' % (rel, e))
            err += 1
            continue
        if rec and rec.get('sha1'):
            chg += 1
            log('ÄNDRAD: %s – den nya versionen är låst, den gamla finns kvar låst i B2' % rel)
        else:
            up += 1
        files[rel] = {'sha1': sha1, 'size': s.st_size, 'mtime': s.st_mtime, 'id': j.get('fileId'), 'till': until,
                      'tid': dt.datetime.now().isoformat(timespec='seconds')}
        save(STATE, st)
    for rel in gone:
        files[rel]['saknas'] = dt.date.today().isoformat()
        log('SAKNAS I DRIVE: %s – kopian i B2 är kvar och låst till %s' % (rel, files[rel].get('till')))
    st['senast'] = dt.datetime.now().isoformat(timespec='seconds')
    save(STATE, st)
    log('Klart: %d nya, %d ändrade, %d saknas i Drive, %d fel. Totalt %d filer låsta.' % (up, chg, len(gone), err, len(files)))
    return 1 if err else 0


def cmd_status():
    st = load(STATE, {'filer': {}})
    f = st.get('filer', {})
    per = {}
    for rel, r in f.items():
        y = rel.split('/')[0]
        per.setdefault(y, [0, 0])
        per[y][0] += 1
        per[y][1] += r.get('size', 0)
    print('Klimatfokus Arkivlås %s' % VERSION)
    print('Senaste körning: %s' % st.get('senast', 'aldrig'))
    for y in sorted(per):
        print('  %s: %d filer, %.1f MB' % (y, per[y][0], per[y][1] / 1e6))
    miss = [r for r in f if f[r].get('saknas')]
    if miss:
        print('\nFinns i B2 men saknas i Drive (%d):' % len(miss))
        for r in miss[:30]:
            print('  ' + r)
    tot = sum(r.get('size', 0) for r in f.values())
    print('\nTotalt %d filer, %.1f MB (gratis upp till 10 GB).' % (len(f), tot / 1e6))


def cmd_install():
    conf_or_die()
    py = sys.executable
    me = os.path.abspath(__file__)
    os.makedirs(os.path.dirname(PLIST), exist_ok=True)
    plist = '''<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0"><dict>
 <key>Label</key><string>se.klimatfokus.arkivlas</string>
 <key>ProgramArguments</key><array><string>%s</string><string>%s</string><string>--tyst</string></array>
 <key>StartInterval</key><integer>3600</integer>
 <key>RunAtLoad</key><true/>
 <key>StandardOutPath</key><string>%s</string>
 <key>StandardErrorPath</key><string>%s</string>
</dict></plist>
''' % (py, me, os.path.join(HOME, 'Library', 'Logs', 'klimatfokus-arkivlas.log'), os.path.join(HOME, 'Library', 'Logs', 'klimatfokus-arkivlas.log'))
    with open(PLIST, 'w', encoding='utf-8') as f:
        f.write(plist)
    subprocess.run(['launchctl', 'unload', PLIST], capture_output=True)
    r = subprocess.run(['launchctl', 'load', PLIST], capture_output=True, text=True)
    if r.returncode:
        print('Kunde inte starta: ' + (r.stderr or r.stdout))
        return
    print('✓ Arkivlåset körs nu automatiskt varje timme (och när datorn startar).')
    print('  Flytta inte den här filen – den körs härifrån: ' + me)
    print('  Om macOS frågar om åtkomst till Google Drive-mappen: välj Tillåt.')
    print('  Rapport: ' + REPORT)


def cmd_uninstall():
    subprocess.run(['launchctl', 'unload', PLIST], capture_output=True)
    try:
        os.remove(PLIST)
    except OSError:
        pass
    print('Automatisk körning avstängd. Redan låsta filer förblir låsta i B2.')


def main():
    ap = argparse.ArgumentParser(description='Klimatfokus Arkivlås – låser Arkiv-mappen i Backblaze B2')
    ap.add_argument('--setup', action='store_true')
    ap.add_argument('--prova', action='store_true')
    ap.add_argument('--status', action='store_true')
    ap.add_argument('--installera', action='store_true')
    ap.add_argument('--avinstallera', action='store_true')
    ap.add_argument('--tyst', action='store_true', help='skriv bara när något händer')
    a = ap.parse_args()
    try:
        if a.setup:
            return cmd_setup()
        if a.prova:
            return cmd_prova()
        if a.status:
            return cmd_status()
        if a.installera:
            return cmd_install()
        if a.avinstallera:
            return cmd_uninstall()
        sys.exit(cmd_run(quiet=a.tyst))
    except B2Fel as e:
        log('FEL: %s' % e)
        sys.exit(1)
    except KeyboardInterrupt:
        print('\nAvbrutet.')


if __name__ == '__main__':
    main()
