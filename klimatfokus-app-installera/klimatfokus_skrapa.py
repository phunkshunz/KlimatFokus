#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Klimatfokus Skrapa  v1.0
=========================
Lokal hjälpreda som letar upp uppgifter om företag (org.nr, adress, telefon,
e-post, hemsida, kontaktpersoner) och skickar förslag till Klimatfokus-appen.

Källor: DuckDuckGo, Bing, Brave Search (API-nyckel), OpenStreetMap, Gemini med Google-sökning (API-nyckel),
allabolag.se, merinfo.se (valfria), företagets egen sajt och Bolagsverkets öppna data
(gratis, kräver client id/secret från Bolagsverket).

Starta:      python klimatfokus_skrapa.py          (Windows: dubbelklicka starta_skrapan.bat; Mac: python3 klimatfokus_skrapa.py)
Testa:       python klimatfokus_skrapa.py --test "Ica Bergvreten" --ort Enköping
Kräver bara Python 3.8+ (inga extra paket).

Hur den beter sig
 - Lyssnar bara på din egen dator (127.0.0.1) och svarar bara appen.
 - Går långsamt med flit (2-3 sek mellan anrop per sajt) så du inte blir blockerad.
 - Blir en sajt blockerad (captcha/403/429) pausas just den källan i 15 minuter.
 - Följer robots.txt på företagens egna sajter.
 - Sparar resultat i klimatfokus_skrapa_cache.json i 30 dagar (inga onödiga omsökningar).
 - Allt som hittas är FÖRSLAG med källa och säkerhet. Appen skriver aldrig över något
   utan att du godkänner.

OBS: allabolag.se och merinfo.se förbjuder i sina användarvillkor automatiserad
insamling. Använd lågt tempo, för eget bruk, och stäng av källorna i appen om du
vill vara helt säker. Sajterna kan också ändra sin layout – kör --test om en källa
slutar ge träffar.
"""
import sys, os, re, json, time, random, threading, argparse, hashlib, unicodedata
import gzip, zlib, base64, ssl, html as htmllib
import urllib.request, urllib.parse, urllib.error
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from html.parser import HTMLParser
from urllib import robotparser

VERSION = '2.0'
PORT = 8765
HERE = os.path.dirname(os.path.abspath(__file__))
CACHE_FILE = os.path.join(HERE, 'klimatfokus_skrapa_cache.json')
CACHE_DAYS = 30
UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) '
      'Chrome/124.0 Safari/537.36')

ALL_SOURCES = ['ddg', 'bing', 'brave', 'osm', 'gemini', 'allabolag', 'merinfo', 'sajt', 'bolagsverket']
SOURCE_NAMES = {'ddg': 'DuckDuckGo', 'bing': 'Bing', 'brave': 'Brave Search', 'osm': 'OpenStreetMap', 'gemini': 'Gemini + Google-sökning', 'allabolag': 'allabolag.se',
                'merinfo': 'merinfo.se', 'sajt': 'Företagets sajt',
                'bolagsverket': 'Bolagsverket (öppna data)'}
# Ändra här om en sajt byter adress till sin sökning
SEARCH_URLS = {
    'ddg': ['https://html.duckduckgo.com/html/?q={q}'],
    'bing': ['https://www.bing.com/search?q={q}&setlang=sv&cc=SE'],
    'allabolag': ['https://www.allabolag.se/what/{q}'],
    'merinfo': ['https://www.merinfo.se/search?q={q}'],
}
GAP = {'html.duckduckgo.com': 3.0, 'www.bing.com': 2.5, 'www.allabolag.se': 3.0,
       'www.merinfo.se': 3.0}
DEFAULT_GAP = 1.5
BLOCK_PAUSE = 15 * 60
MAX_SECONDS_PER_COMPANY = 75

# Domäner som är register/kataloger/sociala medier – aldrig företagets egen hemsida
DIRECTORY_DOMAINS = (
    'allabolag.', 'merinfo.', 'hitta.', 'eniro.', 'ratsit.', 'proff.', 'bolagsfakta.', 'upplysning.',
    'bolagsverket.', 'creditsafe.', 'kompass.', 'linkedin.', 'facebook.', 'instagram.', 'twitter.',
    'x.com', 'youtube.', 'wikipedia.', 'google.', 'bing.', 'duckduckgo.', 'yelp.', 'tripadvisor.',
    'foretagsfakta.', 'bokadirekt.', 'krak.', 'gulasidorna.', 'infobel.', 'europages.', 'dnb.',
    'syna.', 'biznode.', 'bisnode.', 'lexbase.', 'mrkoll.', 'birthday.', 'sverigeforetag.',
    'foretagsupplysningen.', 'bolagslistan.', 'firmenpresse.', 'tiktok.', 'pinterest.', 'reddit.',
    'sok.', 'webbkoll.', 'tidningar.', 'dagensindustri.', 'svd.', 'dn.se', 'poit.', 'kommun.',
)
STOP_TOKENS = {'ab', 'aktiebolag', 'publ', 'hb', 'kb', 'ek', 'för', 'förening', 'ekonomisk', 'i', 'och',
               'the', 'of', 'sverige', 'sweden', 'svenska'}

_lock = threading.Lock()
_last_hit = {}
_down_until = {}
_cache = None
_robots = {}
_work = threading.Semaphore(1)


class Blocked(Exception):
    pass


# ----------------------------------------------------------------- hjälpare
def nfc(s):
    return unicodedata.normalize('NFC', s or '')


def norm_tokens(name):
    s = nfc(name).lower()
    s = re.sub(r'\([^)]*\)', ' ', s)
    s = s.replace('&', ' och ')
    s = re.sub(r'[^0-9a-zåäöéü]+', ' ', s)
    out = []
    for t in s.split():
        if t in STOP_TOKENS:
            continue
        if t.startswith('bostadsrättsförening'):
            t = 'brf'
        out.append(t)
    return out


def name_sim(a, b):
    A, B = set(norm_tokens(a)), set(norm_tokens(b))
    if not A or not B:
        return 0.0
    inter = len(A & B)
    return 0.5 * inter / len(A | B) + 0.5 * inter / min(len(A), len(B))


def luhn_ok(d):
    s = 0
    for i, c in enumerate(reversed(d)):
        n = int(c) * (2 if i % 2 else 1)
        s += n - 9 if n > 9 else n
    return s % 10 == 0


def valid_orgnr(raw):
    d = re.sub(r'\D', '', raw or '')
    if len(d) == 12 and d[:2] in ('16', '19', '20'):
        d = d[2:]
    if len(d) != 10 or d[0] == '0' or not luhn_ok(d):
        return None
    if int(d[2:4]) < 20:        # tredje siffran >= 2 för juridiska personer
        return None
    return d[:6] + '-' + d[6:]


AREA3 = {'011', '013', '016', '018', '019', '021', '023', '026', '031', '033', '035', '036', '040', '042',
         '044', '046', '054', '060', '063', '090', '020', '010'}


def _group(rest):
    n = len(rest)
    if n <= 4:
        return rest
    if n == 5:
        return rest[:3] + ' ' + rest[3:]
    if n == 6:
        return rest[:2] + ' ' + rest[2:4] + ' ' + rest[4:]
    if n == 7:
        return rest[:3] + ' ' + rest[3:5] + ' ' + rest[5:]
    if n == 8:
        return rest[:3] + ' ' + rest[3:6] + ' ' + rest[6:]
    return rest[:-4] + ' ' + rest[-4:-2] + ' ' + rest[-2:]


def fmt_phone(d):
    """Svenskt nummer (siffror med inledande 0) -> läsbart format."""
    if d.startswith('08'):
        return '08-' + _group(d[2:])
    if d.startswith('07') and len(d) == 10:
        return d[:3] + '-' + d[3:6] + ' ' + d[6:8] + ' ' + d[8:]
    if d[:3] in AREA3:
        return d[:3] + '-' + _group(d[3:])
    return d[:4] + '-' + _group(d[4:])


PHONE_RE = re.compile(r'(?<![\w.,@/-])((?:\+46|0046|0)[\d\s\-.()]{6,18}\d)(?!\d)')


def find_phones(text):
    """Returnerar [(visningsnummer, siffror, position)]."""
    out = []
    for m in PHONE_RE.finditer(text):
        raw = m.group(1)
        if re.match(r'\d{4}-\d{2}-\d{2}', raw):
            continue
        s = raw.replace('(0)', '')
        digits = re.sub(r'\D', '', s)
        if s.startswith('+46') or s.startswith('0046'):
            digits = '0' + (digits[2:] if s.startswith('+46') else digits[4:])
        if not (8 <= len(digits) <= 10) or digits.startswith('00') or not digits.startswith('0'):
            continue
        if digits[1] == '0':
            continue
        out.append((fmt_phone(digits), digits, m.start()))
    return out


EMAIL_RE = re.compile(r'[A-Za-z0-9][A-Za-z0-9._%+\-]*@[A-Za-z0-9\-]+(?:\.[A-Za-z0-9\-]+)*\.[A-Za-z]{2,}')
BAD_EMAIL_PARTS = ('sentry', 'example.', 'domain.', 'wixpress', 'yourname', 'email.com', 'noreply',
                   'no-reply', 'donotreply', 'user@', 'name@', 'test@', '@2x', 'godaddy', 'cloudflare')
BAD_EMAIL_END = ('.png', '.jpg', '.jpeg', '.gif', '.svg', '.webp', '.js', '.css')


def deobfuscate(text):
    t = re.sub(r'\s*[\[(]\s*(?:at|snabel-?a|snabel a)\s*[\])]\s*', '@', text, flags=re.I)
    t = re.sub(r'\s+snabel-?a\s+', '@', t, flags=re.I)
    t = re.sub(r'\s*[\[(]\s*(?:dot|punkt)\s*[\])]\s*', '.', t, flags=re.I)
    return t


def find_emails(text):
    out = []
    for m in EMAIL_RE.finditer(deobfuscate(text)):
        e = m.group(0).lower().rstrip('.')
        if any(b in e for b in BAD_EMAIL_PARTS) or e.endswith(BAD_EMAIL_END):
            continue
        out.append(e)
    return out


STREET_RE = re.compile(
    r'(?P<street>[A-ZÅÄÖ][^\n,;|]{2,45}?\s\d{1,3}(?:\s?[A-Za-z])?(?:\s?[-–]\s?\d{1,3})?)'
    r'\s*[,|\n ]\s*(?:SE[- ])?(?P<zip>\d{3}\s?\d{2})\s+(?P<city>[A-ZÅÄÖ][A-Za-zåäöÅÄÖ\-]+(?:\s[A-ZÅÄÖ][a-zåäö]+)?)')
BOX_RE = re.compile(
    r'(?P<street>(?:Box|Postbox|Postfack)\s\d{1,6})\s*[,|\n ]\s*(?:SE[- ])?(?P<zip>\d{3}\s?\d{2})\s+'
    r'(?P<city>[A-ZÅÄÖ][A-Za-zåäöÅÄÖ\-]+(?:\s[A-ZÅÄÖ][a-zåäö]+)?)')
ADDR_LABELS = re.compile(r'^(?:besöksadress|postadress|utdelningsadress|gatuadress|adress|kontor|besök|besöker oss|'
                         r'hitta hit|vi finns på|vårt kontor|huvudkontor|post|address|visit us)\s*[:\-]?\s*', re.I)


def find_addresses(text):
    out = []
    for kind, rx in (('besök', STREET_RE), ('box', BOX_RE)):
        for m in rx.finditer(text):
            street = ADDR_LABELS.sub('', m.group('street').strip())
            street = ADDR_LABELS.sub('', street).strip(' ,')
            if len(street) < 4 or not re.search(r'[A-Za-zåäöÅÄÖ]', street):
                continue
            if kind == 'besök' and re.match(r'(?:box|postbox|postfack)\b', street, re.I):
                continue
            out.append({'street': street, 'zip': re.sub(r'\D', '', m.group('zip')),
                        'city': m.group('city').strip(), 'kind': kind, 'pos': m.start()})
    return out


# --------------------------------------------------------------- HTML-tolkning
class PageParser(HTMLParser):
    BLOCK = {'p', 'div', 'li', 'br', 'tr', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'section', 'article',
             'address', 'footer', 'header', 'ul', 'ol', 'table', 'dt', 'dd', 'blockquote', 'form', 'main'}
    SKIP = {'script', 'style', 'noscript', 'svg', 'template', 'head'}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out = []
        self.skip = 0
        self.links = []
        self.title = ''
        self._in_title = False
        self._a = None
        self._h1 = False
        self.h1 = ''

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == 'title':
            self._in_title = True
            return
        if tag in self.SKIP:
            self.skip += 1
            return
        if tag in self.BLOCK:
            self.out.append('\n')
        if tag == 'td' or tag == 'th':
            self.out.append('\t')
        if tag == 'h1':
            self._h1 = True
        if tag == 'a':
            self._a = [a.get('href') or '', []]

    def handle_endtag(self, tag):
        if tag == 'title':
            self._in_title = False
            return
        if tag in self.SKIP:
            self.skip = max(0, self.skip - 1)
            return
        if tag in self.BLOCK:
            self.out.append('\n')
        if tag == 'h1':
            self._h1 = False
        if tag == 'a' and self._a is not None:
            self.links.append((self._a[0], ' '.join(''.join(self._a[1]).split())))
            self._a = None

    def handle_data(self, data):
        if self._in_title:
            self.title += data
            return
        if self.skip:
            return
        self.out.append(data)
        if self._a is not None:
            self._a[1].append(data)
        if self._h1:
            self.h1 += ' ' + data

    def text(self):
        t = ''.join(self.out).replace('\xa0', ' ')
        lines = [re.sub(r'[ \t]+', ' ', l).strip() for l in t.split('\n')]
        return '\n'.join(l for l in lines if l)


def parse_page(html_text):
    p = PageParser()
    try:
        p.feed(html_text)
        p.close()
    except Exception:
        pass
    return p


def script_jsons(html_text):
    """JSON-LD och __NEXT_DATA__ / andra JSON-block."""
    out = []
    for m in re.finditer(r'<script[^>]*?(?:type=["\']application/(?:ld\+)?json["\']|id=["\']__NEXT_DATA__["\'])[^>]*>(.*?)</script>',
                         html_text, re.S | re.I):
        try:
            out.append(json.loads(m.group(1).strip()))
        except Exception:
            continue
    return out


def walk(obj):
    if isinstance(obj, dict):
        yield obj
        for v in obj.values():
            yield from walk(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from walk(v)


def _s(v):
    if isinstance(v, str):
        return v.strip()
    if isinstance(v, (int, float)):
        return str(v)
    return ''


ORG_KEYS = {'orgnr', 'orgnumber', 'organisationnumber', 'organizationnumber', 'organisationsnummer',
            'orgnummer', 'registrationnumber', 'organisation_number', 'org_nr', 'vatid', 'taxid'}
NAME_KEYS = ('legalname', 'name', 'companyname', 'displayname', 'foretagsnamn', 'company_name', 'firmanamn')
WEB_KEYS = ('homepage', 'website', 'hemsida', 'webbplats', 'web', 'homepageurl', 'websiteurl')


def company_dicts(objs):
    """Hittar 'företagsliknande' dictar i JSON (JSON-LD eller sajtens egen data)."""
    found = []
    for root in objs:
        for d in walk(root):
            low = {str(k).lower(): v for k, v in d.items()}
            info = {'orgnr': None, 'name': '', 'phones': [], 'emails': [], 'street': '', 'zip': '',
                    'city': '', 'website': '', 'persons': []}
            for k in ORG_KEYS:
                if k in low and valid_orgnr(re.sub(r'^SE', '', _s(low[k]))[:12]):
                    info['orgnr'] = valid_orgnr(re.sub(r'^SE', '', _s(low[k]))[:12])
            for k in NAME_KEYS:
                if _s(low.get(k)):
                    info['name'] = _s(low[k])
                    break
            for k, v in low.items():
                if ('phone' in k or k.startswith('tel') or 'telefon' in k) and _s(v):
                    for disp, dig, _ in find_phones(_s(v)):
                        info['phones'].append((disp, dig))
                if 'mail' in k and _s(v):
                    info['emails'] += find_emails(_s(v))
                if k in WEB_KEYS and re.match(r'https?://', _s(v)):
                    info['website'] = _s(v)
            addr = None
            for k in ('address', 'visitoraddress', 'besoksadress', 'postaladdress', 'streetaddress', 'location'):
                if k in low:
                    addr = low[k]
                    break
            flat = {}
            for src in (addr if isinstance(addr, dict) else {}, low):
                for k, v in (src.items() if isinstance(src, dict) else []):
                    flat.setdefault(str(k).lower(), v)
            if _s(flat.get('streetaddress') or flat.get('street') or flat.get('gatuadress') or flat.get('addressline1')):
                info['street'] = _s(flat.get('streetaddress') or flat.get('street') or flat.get('gatuadress') or flat.get('addressline1'))
                info['zip'] = re.sub(r'\D', '', _s(flat.get('postalcode') or flat.get('zipcode') or flat.get('zip') or flat.get('postnr')))
                info['city'] = _s(flat.get('addresslocality') or flat.get('city') or flat.get('postort') or flat.get('town') or flat.get('locality'))
            elif isinstance(addr, str) and addr.strip():
                am = find_addresses(addr)
                if am:
                    info['street'], info['zip'], info['city'] = am[0]['street'], am[0]['zip'], am[0]['city']
            t = low.get('@type')
            types = ' '.join(t) if isinstance(t, list) else _s(t)
            if 'person' in types.lower() and _s(low.get('name')):
                info['persons'].append({'namn': _s(low.get('name')), 'roll': _s(low.get('jobtitle')),
                                        'epost': (find_emails(_s(low.get('email'))) or [''])[0],
                                        'tel': (find_phones(_s(low.get('telephone'))) or [('',)])[0][0]})
            if info['orgnr'] or info['phones'] or info['emails'] or info['street'] or info['persons']:
                found.append(info)
    return found


# ----------------------------------------------------------------- nätverk
def polite(host):
    gap = GAP.get(host, DEFAULT_GAP)
    with _lock:
        now = time.time()
        wait = _last_hit.get(host, 0) + gap - now
        _last_hit[host] = now + max(wait, 0) + random.uniform(0, 0.5)
    if wait > 0:
        time.sleep(wait + random.uniform(0, 0.5))


def decode_body(raw, headers):
    enc = (headers.get('Content-Encoding') or '').lower()
    try:
        if enc == 'gzip':
            raw = gzip.decompress(raw)
        elif enc == 'deflate':
            raw = zlib.decompress(raw)
    except Exception:
        pass
    cs = None
    m = re.search(r'charset=([\w\-]+)', headers.get('Content-Type') or '', re.I)
    if m:
        cs = m.group(1)
    if not cs:
        m = re.search(rb'<meta[^>]+charset=["\']?([\w\-]+)', raw[:4096], re.I)
        cs = m.group(1).decode('ascii', 'ignore') if m else 'utf-8'
    try:
        return raw.decode(cs, 'replace')
    except LookupError:
        return raw.decode('utf-8', 'replace')


BLOCK_MARKERS = ('just a moment', 'cf-challenge', 'challenge-platform', 'captcha', 'anomaly-modal',
                 'bots use duckduckgo', 'unusual traffic', 'access denied', 'attention required')


SSL_STATE = {'strict': False, 'fallback': False}


def _ctx(verify=True):
    c = ssl.create_default_context()
    if not verify:
        c.check_hostname = False
        c.verify_mode = ssl.CERT_NONE
        return c
    try:
        import certifi
        c.load_verify_locations(certifi.where())
    except Exception:
        pass
    return c


def _urlopen(req, timeout):
    """Öppnar URL. Om datorns certifikatkedja är trasig (vanligt på Mac eller bakom antivirus/VPN som
    granskar trafik) läses de OFFENTLIGA sidorna ändå utan certifikatkontroll – inga inloggningar eller
    lösenord skickas någonsin. Stäng av med --sakert."""
    verify = not SSL_STATE['fallback']
    try:
        return urllib.request.urlopen(req, timeout=timeout, context=_ctx(verify))
    except (urllib.error.URLError, ssl.SSLError) as e:
        txt = str(e)
        if verify and not SSL_STATE['strict'] and 'CERTIFICATE_VERIFY_FAILED' in txt:
            SSL_STATE['fallback'] = True
            print('\n[!] Certifikatfel på den här datorn (troligen antivirus/VPN eller saknade certifikat).')
            print('    Fortsätter utan certifikatkontroll för denna körning – bara offentliga sidor läses.')
            print('    Starta med --sakert för att stänga av detta.\n')
            return urllib.request.urlopen(req, timeout=timeout, context=_ctx(False))
        raise


def http_get(url, timeout=11, max_bytes=1_500_000):
    """Returnerar (slutlig_url, text). Kastar Blocked vid captcha/403/429."""
    host = urllib.parse.urlsplit(url).netloc
    polite(host)
    req = urllib.request.Request(url, headers={
        'User-Agent': UA, 'Accept': 'text/html,application/xhtml+xml,application/json;q=0.9,*/*;q=0.8',
        'Accept-Language': 'sv-SE,sv;q=0.9,en;q=0.5', 'Accept-Encoding': 'gzip, deflate'})
    try:
        r = _urlopen(req, timeout)
    except urllib.error.HTTPError as e:
        if e.code in (403, 429, 503):
            raise Blocked('HTTP %d' % e.code)
        raise
    ctype = (r.headers.get('Content-Type') or '').lower()
    if ctype and not any(x in ctype for x in ('html', 'json', 'text', 'xml')):
        raise ValueError('inte en webbsida (%s)' % ctype)
    raw = r.read(max_bytes + 1)[:max_bytes]
    text = decode_body(raw, r.headers)
    if r.status == 202 and 'duckduckgo' in host:
        raise Blocked('DuckDuckGo svarade 202 (misstänkt bot)')
    head = text[:6000].lower()
    if any(m in head for m in BLOCK_MARKERS) and len(text) < 60000:
        raise Blocked('captcha/blockering')
    return r.geturl(), text


def robots_ok(url):
    sp = urllib.parse.urlsplit(url)
    base = '%s://%s' % (sp.scheme, sp.netloc)
    rp = _robots.get(base)
    if rp is None:
        rp = robotparser.RobotFileParser()
        try:
            _, txt = http_get(base + '/robots.txt', timeout=6)
            rp.parse(txt.splitlines())
        except Blocked:
            rp.parse([])
        except Exception:
            rp.parse([])
        _robots[base] = rp
    try:
        return rp.can_fetch('*', url)
    except Exception:
        return True


# ------------------------------------------------------------ sökresultat
def decode_redirect(href):
    if href.startswith('//'):
        href = 'https:' + href
    sp = urllib.parse.urlsplit(href)
    q = urllib.parse.parse_qs(sp.query)
    if 'duckduckgo.com' in sp.netloc and 'uddg' in q:
        return q['uddg'][0]
    if 'bing.com' in sp.netloc and sp.path.startswith('/ck/') and 'u' in q:
        u = q['u'][0]
        if u.startswith('a1'):
            try:
                b = u[2:] + '=' * (-len(u[2:]) % 4)
                return base64.urlsafe_b64decode(b).decode('utf-8', 'replace')
            except Exception:
                return href
    return href


class ResultParser(HTMLParser):
    """Plockar träffar (titel, url, utdrag) ur DuckDuckGo-html och Bing."""

    def __init__(self, kind):
        super().__init__(convert_charrefs=True)
        self.kind = kind
        self.results = []
        self._cur = None
        self._in_title_a = False
        self._in_algo = False
        self._in_h2 = False
        self._snip_tag = None
        self._snip_on_p = False

    def _new(self, href):
        self._cur = {'url': decode_redirect(href), 'title': '', 'snippet': ''}
        self.results.append(self._cur)

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        cls = a.get('class') or ''
        if self.kind == 'ddg':
            if tag == 'a' and 'result__a' in cls and a.get('href'):
                self._new(a['href'])
                self._in_title_a = True
            elif 'result__snippet' in cls and self._cur is not None:
                self._snip_tag = tag
        else:
            if tag == 'li' and 'b_algo' in cls:
                self._in_algo = True
                self._cur = None
            elif tag == 'h2' and self._in_algo:
                self._in_h2 = True
            elif tag == 'a' and self._in_h2 and a.get('href') and self._cur is None:
                self._new(a['href'])
                self._in_title_a = True
            elif tag == 'p' and self._cur is not None and not self._cur['snippet']:
                self._snip_on_p = True

    def handle_endtag(self, tag):
        if tag == 'a':
            self._in_title_a = False
        if tag == 'h2':
            self._in_h2 = False
        if tag == 'p':
            self._snip_on_p = False
        if self._snip_tag and tag == self._snip_tag:
            self._snip_tag = None

    def handle_data(self, data):
        if self._cur is None:
            return
        if self._in_title_a:
            self._cur['title'] += data
        elif self._snip_tag or self._snip_on_p:
            self._cur['snippet'] += data


def parse_search(kind, text):
    p = ResultParser(kind)
    try:
        p.feed(text)
        p.close()
    except Exception:
        pass
    out = []
    for r in p.results:
        r['title'] = ' '.join(r['title'].split())
        r['snippet'] = ' '.join(r['snippet'].split())
        if re.match(r'https?://', r['url']):
            out.append(r)
    return out


def domain_of(url):
    h = urllib.parse.urlsplit(url).netloc.lower()
    return re.sub(r'^www\.', '', h)


def is_directory(url):
    d = domain_of(url)
    return any(x in d for x in DIRECTORY_DOMAINS)


def site_score(name, url, title, snippet):
    toks = [t for t in norm_tokens(name) if len(t) >= 3 and t != 'brf']
    dom = re.sub(r'[^a-zåäö0-9]', '', domain_of(url).rsplit('.', 1)[0])
    s = 0.0
    if toks:
        s += 0.55 * sum(1 for t in toks if t in dom) / len(toks)
        joined = ''.join(toks)
        if joined and joined in dom:
            s += 0.2
    s += 0.35 * max(name_sim(name, title), name_sim(name, snippet) * 0.7)
    return min(s, 1.0)


# ------------------------------------------------------- sidor -> uppgifter
CONTACT_HINT = re.compile(r'kontakt|contact|om-?\s?oss|om\s+oss|about|hitta|besök|kundtjänst|medarbetare|personal|'
                          r'styrelse|förvaltning|team|vår\s+organisation|ansvariga', re.I)
ROLE_WORDS = [
    ('fastighetsansvarig', 1.0), ('fastighetsförvaltare', 1.0), ('fastighetschef', 1.0), ('fastighetsskötare', 1.0),
    ('fastighetsingenjör', 1.0), ('driftansvarig', 1.0), ('driftchef', 1.0), ('driftingenjör', 1.0),
    ('driftstekniker', 1.0), ('driftsamordnare', 1.0), ('teknisk förvaltare', 1.0), ('teknisk chef', 1.0),
    ('teknisk samordnare', 1.0), ('vaktmästare', 1.0), ('serviceansvarig', 0.9), ('servicechef', 0.9),
    ('områdeschef', 0.8), ('förvaltningschef', 0.8), ('förvaltare', 0.9), ('butikschef', 0.9), ('platschef', 0.9),
    ('restaurangchef', 0.8), ('hotellchef', 0.8), ('miljöansvarig', 0.8), ('miljösamordnare', 0.8),
    ('säkerhetschef', 0.7), ('kvalitetschef', 0.6), ('inköpschef', 0.6), ('inköpare', 0.6), ('ekonomichef', 0.5),
    ('kontorschef', 0.6), ('verkställande direktör', 0.7), ('vd', 0.7), ('styrelseordförande', 0.7),
    ('ordförande', 0.7), ('kontaktperson', 0.6), ('facility manager', 0.9), ('property manager', 0.9),
    ('teknisk ansvarig', 1.0), ('husansvarig', 0.9), ('förvaltningsansvarig', 0.9), ('fastighetsgruppen', 0.8),
    ('sekreterare', 0.5), ('kassör', 0.5), ('styrelseledamot', 0.5), ('suppleant', 0.3),
]
ROLE_RES = [(re.compile(r'(?<![a-zåäö])' + re.escape(r) + r'[a-zåäö]{0,2}(?![a-zåäö])', re.I), r, w)
            for r, w in sorted(ROLE_WORDS, key=lambda x: -len(x[0]))]
NAME_RE = re.compile(r'(?<![A-Za-zÅÄÖåäöé])([A-ZÅÄÖ][a-zåäöé]{1,19}(?:[-\s][A-ZÅÄÖ][a-zåäöé]{1,19}){1,2})(?![A-Za-zÅÄÖåäöé])')
BAD_NAME = set('''kontakt kontakta telefon tel mobil mail epost e-post adress stockholm sverige besöksadress postadress öppettider
vår våra om oss hem start meny sök logga in hitta kundtjänst växel reception styrelse styrelsen förening föreningen
fastighet fastigheter förvaltning drift teknik service vaktmästeri brf hsb riksbyggen sbc ab aktiebolag AB norr söder
väst öst city centrum upplands bro ekerö enköping vallentuna håbo sundbyberg bromma kista spånga vällingby hässelby
januari februari mars april maj juni juli augusti september oktober november december måndag tisdag onsdag torsdag
fredag lördag söndag nyheter aktuellt press jobb karriär cookies integritet policy läs mer'''.lower().split())


def good_name(n):
    toks = re.split(r'[-\s]+', n.lower())
    if len(toks) < 2 or len(toks) > 3:
        return False
    if any(t in BAD_NAME for t in toks):
        return False
    if any(r.search(n) for r, _, _ in ROLE_RES):
        return False
    return True


def find_persons(text, links):
    lines = text.split('\n')
    out, seen = [], set()
    for i, line in enumerate(lines):
        role = None
        for rx, r, w in ROLE_RES:
            if rx.search(line):
                role = (r, w, rx)
                break
        if not role:
            continue
        window = lines[max(0, i - 1):i + 3]
        name = None
        order = [line] + [lines[j] for j in (i - 1, i + 1, i + 2) if 0 <= j < len(lines)]
        for cand in order:
            cand_clean = role[2].sub(' ', cand)
            for m in NAME_RE.finditer(cand_clean):
                if good_name(m.group(1)):
                    name = m.group(1)
                    break
            if name:
                break
        if not name or name.lower() in seen:
            continue
        seen.add(name.lower())
        blob = '\n'.join(window)
        em = find_emails(blob)
        ph = find_phones(blob)
        out.append({'namn': name, 'roll': role[0].capitalize(), 'epost': em[0] if em else '',
                    'tel': ph[0][0] if ph else '', 'vikt': role[1], 'konf': 0.45 + 0.12 * bool(em or ph) + 0.1 * role[1]})
    for href, txt in links:
        if href.lower().startswith('mailto:') and txt and NAME_RE.fullmatch(txt) and good_name(txt):
            e = (find_emails(urllib.parse.unquote(href[7:].split('?')[0])) or [''])[0]
            if txt.lower() not in seen and e:
                seen.add(txt.lower())
                out.append({'namn': txt, 'roll': '', 'epost': e, 'tel': '', 'vikt': 0.5, 'konf': 0.5})
    out.sort(key=lambda p: -p['konf'])
    return out[:6]


def extract_page(html_text, url, strict=False):
    """Plockar ut uppgifter ur en sida. strict=True för katalogsidor (mindre regex-gissning)."""
    p = parse_page(html_text)
    text = p.text()
    res = {'title': ' '.join(p.title.split()), 'h1': ' '.join(p.h1.split()), 'links': p.links, 'text': text,
           'emails': {}, 'phones': {}, 'addrs': [], 'orgnrs': {}, 'persons': [], 'website': ''}
    jsons = script_jsons(html_text)
    for c in company_dicts(jsons):
        for disp, dig in c['phones']:
            res['phones'].setdefault(dig, [disp, 0.0])[1] = max(res['phones'].get(dig, [disp, 0])[1], 0.75)
        for e in c['emails']:
            res['emails'][e] = max(res['emails'].get(e, 0), 0.7)
        if c['street']:
            res['addrs'].append({'street': c['street'], 'zip': c['zip'], 'city': c['city'], 'conf': 0.78})
        if c['orgnr']:
            res['orgnrs'][c['orgnr']] = max(res['orgnrs'].get(c['orgnr'], 0), 0.6)
        if c['website'] and not res['website']:
            res['website'] = c['website']
        res['persons'] += [dict(pp, konf=0.6, vikt=0.8) for pp in c['persons']]
    for href, txt in p.links:
        hl = href.lower()
        if hl.startswith('mailto:'):
            for e in find_emails(urllib.parse.unquote(href[7:].split('?')[0])):
                res['emails'][e] = max(res['emails'].get(e, 0), 0.72)
        elif hl.startswith('tel:'):
            for disp, dig, _ in find_phones(urllib.parse.unquote(href[4:])) or []:
                cur = res['phones'].get(dig, [disp, 0.0])
                res['phones'][dig] = [disp, max(cur[1], 0.72)]
    if not strict:
        for e in find_emails(text):
            res['emails'][e] = max(res['emails'].get(e, 0), 0.55)
        for disp, dig, pos in find_phones(text):
            before = text[max(0, pos - 25):pos].lower()
            if 'fax' in before or 'bankgiro' in before or 'plusgiro' in before or 'org' in before:
                continue
            kw = re.search(r'tel|telefon|växel|ring|kundtjänst|kontakt|reception|mobil|tfn|felanmälan|jour|expedition', before)
            cur = res['phones'].get(dig, [disp, 0.0])
            res['phones'][dig] = [disp, max(cur[1], 0.62 if kw else 0.4)]
        for a in find_addresses(text):
            res['addrs'].append({'street': a['street'], 'zip': a['zip'], 'city': a['city'],
                                 'conf': 0.55 if a['kind'] == 'besök' else 0.4})
        for m in re.finditer(r'(?:org(?:anisations)?\.?\s?(?:nr|nummer)\.?[:\s]*|org\.nr[:\s]*)(\d{6}[-\s]?\d{4})',
                             text, re.I):
            o = valid_orgnr(m.group(1))
            if o:
                res['orgnrs'][o] = max(res['orgnrs'].get(o, 0), 0.8)
        res['persons'] += find_persons(text, p.links)
    else:
        for m in re.finditer(r'(?:org(?:anisations)?\.?\s?(?:nr|nummer)\.?[:\s]*)(\d{6}[-\s]?\d{4})', text, re.I):
            o = valid_orgnr(m.group(1))
            if o:
                res['orgnrs'][o] = max(res['orgnrs'].get(o, 0), 0.7)
        for a in find_addresses('\n'.join(l for i, l in enumerate(text.split('\n'))
                                            if ADDR_LABELS.match(l) or (i and ADDR_LABELS.match(text.split('\n')[i - 1])))):
            res['addrs'].append({'street': a['street'], 'zip': a['zip'], 'city': a['city'], 'conf': 0.5})
    return res


def contact_links(links, base_url):
    host = domain_of(base_url)
    scored = []
    for href, txt in links:
        if not href or href.startswith(('#', 'javascript:', 'mailto:', 'tel:')):
            continue
        full = urllib.parse.urljoin(base_url, href).split('#')[0]
        if domain_of(full) != host:
            continue
        hay = (href + ' ' + txt).lower()
        if CONTACT_HINT.search(hay):
            pri = 0 if re.search(r'kontakt|contact', hay) else 1
            scored.append((pri, len(full), full))
    seen, out = set(), []
    for _, _, f in sorted(scored):
        if f not in seen:
            seen.add(f)
            out.append(f)
    return out[:3]


# -------------------------------------------------------------- aggregering
class Agg:
    def __init__(self):
        self.f = {}

    def add(self, field, key, value, conf, source, url='', **extra):
        d = self.f.setdefault(field, {})
        e = d.get(key)
        if not e:
            d[key] = {'v': value, 'p': 1 - conf, 'kallor': [source], 'url': url, 'best': conf, **extra}
        else:
            e['p'] *= (1 - conf)
            if source not in e['kallor']:
                e['kallor'].append(source)
            if conf > e['best']:
                e['best'], e['url'] = conf, url or e['url']
                for k, v in extra.items():
                    if v:
                        e[k] = v

    def boost(self, field, pred, delta):
        for k, e in self.f.get(field, {}).items():
            if pred(k, e):
                e['p'] *= (1 - delta)

    def out(self, field, limit=4):
        rows = []
        for e in self.f.get(field, {}).values():
            r = {k: v for k, v in e.items() if k not in ('p', 'best')}
            r['konf'] = round(min(0.98, 1 - e['p']), 2)
            if field == 'kontakter':
                r['namn'] = r['v']
            rows.append(r)
        rows.sort(key=lambda r: -r['konf'])
        return rows[:limit]


def merge_extract(agg, ex, source, url, factor, expect_ort=''):
    eo = (expect_ort or '').lower().strip()
    # v2.0: kedjor (ICA, Circle K, Tele2 …): sidan har adresser men ingen i kundens ort -> troligen huvudkontoret
    hq = bool(eo and ex['addrs'] and not any(eo in (a.get('city') or '').lower() for a in ex['addrs']))
    pf = factor * (0.7 if hq else 1.0)
    for o, c in ex['orgnrs'].items():
        agg.add('orgnr', o, o, min(0.95, c * factor), source, url)
    for dig, (disp, c) in ex['phones'].items():
        agg.add('telefon', dig, disp, min(0.95, c * pf), source, url)
    for e, c in ex['emails'].items():
        agg.add('epost', e, e, min(0.95, c * pf), source, url)
    for a in ex['addrs']:
        c = a['conf'] * factor
        if eo and a.get('city'):
            if eo in a['city'].lower():
                c = min(0.95, c + 0.1)
            else:
                c *= 0.55   # adress i annan ort än kunden

        key = re.sub(r'\W+', '', (a['street'] + a['zip']).lower())
        agg.add('adress', key, a['street'], min(0.95, c), source, url, postnr=a['zip'], ort=a['city'])
    for pp in ex['persons']:
        agg.add('kontakter', pp['namn'].lower(), pp['namn'], min(0.9, pp.get('konf', 0.5) * pf), source, url,
                roll=pp.get('roll', ''), epost=pp.get('epost', ''), tel=pp.get('tel', ''))


# ------------------------------------------------- bostadsrättsföreningar
BRF_RE = re.compile(r'^(?:hsb[:\s-]+|riksbyggens?\s+)?(?:brf|bostadsrättsförening(?:en)?)\b', re.I)
# Vanliga förvaltare av bostadsrättsföreningar (ekonomisk/teknisk förvaltning)
FORVALTARE = [
    ('HSB', re.compile(r'\bHSB\b|hsb\.se', re.I)),
    ('Riksbyggen', re.compile(r'riksbyggen', re.I)),
    ('SBC (Sveriges BostadsrättsCentrum)', re.compile(r'\bSBC\b|sbc\.se|bostadsrättscentrum', re.I)),
    ('Nabo', re.compile(r'\bnabo\b|nabo\.se', re.I)),
    ('Bredablick', re.compile(r'bredablick', re.I)),
    ('Simpleko', re.compile(r'simpleko', re.I)),
    ('Fastighetsägarna', re.compile(r'fastighetsägarna', re.I)),
    ('Storholmen Förvaltning', re.compile(r'storholmen', re.I)),
    ('Delagott', re.compile(r'delagott', re.I)),
]
FORV_HINT = re.compile(r'förvalt|förvaltare|förvaltning|förvaltas|ekonomisk förvaltning|teknisk förvaltning|felanmälan|kundtjänst', re.I)
ROLE_MAIL = ('styrelsen', 'styrelse', 'ordforande', 'ordf', 'info', 'kontakt', 'fastighet', 'forvaltning', 'teknik', 'felanmalan')


def is_brf(name):
    return bool(BRF_RE.search(name or ''))


# v2.0: kunder som heter som en fastighet ("Magneten 25", "Vallentuna 1:474 AB", "Skultuna 3")
FAST_RE = re.compile(r'^[A-ZÅÄÖa-zåäö][\wåäöÅÄÖé\-]{2,}(?:\s[A-ZÅÄÖa-zåäö][\wåäöÅÄÖé\-]{1,}){0,2}\s\d{1,4}(?::\d{1,4})?(?:\s+(?:AB|HB|KB))?$')


def is_fastighet(name):
    return bool(FAST_RE.match((name or '').strip())) and not is_brf(name)


def split_name_addr(name):
    """'Tele2 Sverige, Borgarfjordsgatan 16' -> ('Tele2 Sverige', 'Borgarfjordsgatan 16')"""
    if ',' in name:
        base, rest = name.split(',', 1)
        rest = rest.strip()
        if re.search(r'[A-Za-zÅÄÖåäö]{3,}\s?\d', rest) and len(base.strip()) >= 2:
            return base.strip(), rest
    return name, ''


OWNER_RES = [
    (re.compile(r'\b((?:Brf|BRF|Bostadsrättsföreningen|Bostadsrättsförening)\s+[A-ZÅÄÖ0-9][\wåäöÅÄÖé\-]*(?:\s(?:nr\s)?[A-ZÅÄÖ0-9][\wåäöÅÄÖé\-]*){0,3})'), 0.6),
    (re.compile(r'\b((?:HSB\s+Brf|Riksbyggen\s+Brf)\s+[A-ZÅÄÖ0-9][\wåäöÅÄÖé\-]*(?:\s[A-ZÅÄÖ0-9][\wåäöÅÄÖé\-]*){0,2})'), 0.6),
    (re.compile(r'\b([A-ZÅÄÖ][\wåäöÅÄÖé&\-]+(?:\s[A-ZÅÄÖ][\wåäöÅÄÖé&\-]+){0,2}\s(?:Fastigheter|Fastighets\s?AB|Fastighet\s?AB|Förvaltning\s?AB|Fastighetsförvaltning\s?AB|Bostäder\s?AB|Bostads\s?AB))\b'), 0.5),
    (re.compile(r'(?:ägs|förvaltas)\s+av\s+([A-ZÅÄÖ][\wåäöÅÄÖé&\-]+(?:\s[A-ZÅÄÖ][\wåäöÅÄÖé&\-]+){0,3})'), 0.55),
]
OWNER_BAD = re.compile(r'^(?:Brf|BRF|Bostadsrättsförening(?:en)?)\s+(?:i|på|och|med|för|som|är|nära|vid|lägenhet)\b', re.I)


def find_owners(text):
    out = {}
    for rx, w in OWNER_RES:
        for m in rx.finditer(text or ''):
            n = ' '.join(m.group(1).split()).rstrip('.,;:')
            if len(n) < 6 or len(n) > 60 or OWNER_BAD.match(n):
                continue
            n = re.sub(r'^BRF\b', 'Brf', n)
            n = re.sub(r'^(?:Kontakta|Kontakt|Hos|Om|Från|Via|Till|Med|Och|Hyr|Hyresvärd|Ring|Mejla|Se|Läs)\s+', '', n)
            if len(n) < 6:
                continue
            out[n] = max(out.get(n, 0), w)
    return list(out.items())


def find_forvaltare(text, url=''):
    """Letar efter kända förvaltare nära ord som förvaltning/felanmälan. Returnerar [(namn, säkerhet)]."""
    out = {}
    host = domain_of(url) if url else ''
    for disp, rx in FORVALTARE:
        if host and rx.search(host):
            out[disp] = max(out.get(disp, 0), 0.6)
        for m in rx.finditer(text or ''):
            near = text[max(0, m.start() - 70):m.end() + 70]
            c = 0.7 if FORV_HINT.search(near) else 0.3
            out[disp] = max(out.get(disp, 0), c)
    return sorted(out.items(), key=lambda x: -x[1])


# ---------------------------------------------------------- huvudflödet
def clean_name(n):
    return ' '.join(re.sub(r'\([^)]*\)', ' ', nfc(n)).split())


def now_left(t0):
    return MAX_SECONDS_PER_COMPANY - (time.time() - t0)


def run_search(kind, query, st):
    """Returnerar lista träffar; uppdaterar status-dict st."""
    if _down_until.get(kind, 0) > time.time():
        st.update(status='pausad', info='Blockerad nyligen – pausad %d min' % ((_down_until[kind] - time.time()) // 60 + 1))
        return []
    last = None
    for tmpl in SEARCH_URLS[kind]:
        url = tmpl.format(q=urllib.parse.quote_plus(query))
        try:
            final, text = http_get(url)
        except Blocked as e:
            _down_until[kind] = time.time() + BLOCK_PAUSE
            st.update(status='blockerad', info=str(e))
            return []
        except Exception as e:
            last = e
            continue
        res = parse_search(kind, text)
        st.update(status='ok' if res else 'ingen träff', info='%d träffar' % len(res), url=final)
        if not res:
            st['info'] = 'Inga träffar tolkades (sidan ändrad eller ingen träff)'
        return res
    st.update(status='fel', info=str(last)[:120])
    return []


# ---------- Nya källor (v1.3): Brave Search API, OpenStreetMap, Gemini med Google-sökning ----------
BRAVE_URL = os.environ.get('KF_BRAVE_URL', 'https://api.search.brave.com/res/v1/web/search?q={q}&count=10&country=SE&search_lang=sv')
OSM_URL = os.environ.get('KF_OSM_URL', 'https://nominatim.openstreetmap.org/search?q={q}&format=jsonv2&addressdetails=1&extratags=1&limit=5&countrycodes=se')
GEMINI_BASE = os.environ.get('KF_GEMINI_BASE', 'https://generativelanguage.googleapis.com/v1beta')
GEMINI_URL = os.environ.get('KF_GEMINI_URL', '')   # tvinga en exakt adress (test)
_gem_model = {}
_osm_last = [0.0]


def gemini_candidates(models):
    """Alla vanliga flash-modeller som kan generateContent, nyaste först, sedan flash-lite."""
    flash, lite = [], []
    for m in models:
        nm = (m.get('name') or '').replace('models/', '')
        if 'generateContent' not in (m.get('supportedGenerationMethods') or []):
            continue
        mm = re.match(r'^gemini-(\d+(?:\.\d+)?)-flash(-lite)?$', nm)
        if mm:
            (lite if mm.group(2) else flash).append((float(mm.group(1)), nm))
    return [n for _, n in sorted(flash, reverse=True)] + [n for _, n in sorted(lite, reverse=True)]


def gemini_models(key, fresh=False):
    if not fresh and _gem_model.get(key):
        return _gem_model[key]
    j = api_json(GEMINI_BASE + '/models?pageSize=200', {'x-goog-api-key': key}, timeout=20)
    c = gemini_candidates(j.get('models') or [])
    if c:
        _gem_model[key] = c
    return c


def gemini_call(key, body, st):
    """Provar modeller i tur och ordning. 429 (kvot slut) eller 404 → nästa modell. Returnerar json eller None."""
    if GEMINI_URL:
        return api_json(GEMINI_URL, {'x-goog-api-key': key}, body, timeout=45)
    errs = []
    for fresh in (False, True):
        cands = gemini_models(key, fresh)
        if not cands:
            st.update(status='fel', info='Hittade ingen Gemini-modell som din nyckel får använda')
            return None
        for model in cands[:5]:
            for retry in (0, 1):
                try:
                    j = api_json('%s/models/%s:generateContent' % (GEMINI_BASE, model), {'x-goog-api-key': key}, body, timeout=45)
                    _gem_model[key] = [model] + [m for m in cands if m != model]   # kom ihåg modellen som fungerade
                    return j
                except urllib.error.HTTPError as e:
                    raw = ''
                    try:
                        raw = e.read().decode('utf-8', 'replace')
                    except Exception:
                        pass
                    if e.code == 429:
                        dm = re.search(r'retryDelay"?\s*:\s*"?(\d+)s', raw)
                        if retry == 0 and dm and int(dm.group(1)) <= 30:
                            time.sleep(int(dm.group(1)) + 1)   # tillfällig minutgräns – vänta och försök igen
                            continue
                        errs.append('%s: kvoten slut' % model)
                        break
                    if e.code == 404:
                        errs.append('%s: finns inte' % model)
                        break
                    if e.code in (400, 401, 403):
                        try:
                            msg = json.loads(raw).get('error', {}).get('message', '')[:140]
                        except Exception:
                            msg = ''
                        st.update(status='fel', info='Gemini svarade %d – nyckeln godkänns inte eller saknar behörighet%s' % (e.code, ': ' + msg if msg else ''))
                        return None
                    errs.append('%s: HTTP %d' % (model, e.code))
                    break
        if not any('finns inte' in x for x in errs):
            break   # ny modelllista hjälper bara om modeller försvunnit
    quota = errs and all('kvoten' in x for x in errs)
    st.update(status='fel', info=('Kvoten för din API-nyckel är slut på alla provade modeller (%s). ' % ', '.join(x.split(':')[0] for x in errs[:3]) +
              'Gemini Pro-abonnemanget gäller bara Gemini-appen – API-nyckelns kvot sätts i Google AI Studio (aistudio.google.com → API keys / Usage). Där kan du aktivera fakturering för högre kvot, eller vänta till kvoten nollställs.') if quota else 'Gemini fungerade inte: ' + '; '.join(errs[:3]))
    return None


def api_json(url, headers=None, body=None, timeout=30):
    data = json.dumps(body).encode('utf-8') if body is not None else None
    hd = {'User-Agent': UA, 'Accept': 'application/json'}
    if body is not None:
        hd['Content-Type'] = 'application/json'
    hd.update(headers or {})
    req = urllib.request.Request(url, data=data, headers=hd)
    r = _urlopen(req, timeout)
    return json.loads(decode_body(r.read(2_000_000), r.headers))


def brave_search(query, key, st):
    if not key:
        st.update(status='nyckel saknas', info='Lägg in Brave API-nyckel i Inställningar')
        return []
    try:
        j = api_json(BRAVE_URL.format(q=urllib.parse.quote_plus(query)), {'X-Subscription-Token': key})
    except urllib.error.HTTPError as e:
        st.update(status='fel', info='Brave svarade %s%s' % (e.code, ' – nyckeln godkänns inte' if e.code in (401, 403) else ''))
        return []
    except Exception as e:
        st.update(status='fel', info=str(e)[:100])
        return []
    res = [{'title': r.get('title', ''), 'url': r.get('url', ''), 'snippet': re.sub(r'<[^>]+>', '', r.get('description', ''))}
           for r in (j.get('web') or {}).get('results', []) if r.get('url')]
    st.update(status='ok' if res else 'ingen träff', info='%d träffar' % len(res))
    return res


def osm_lookup(name, ort, agg, st):
    wait = _osm_last[0] + 1.2 - time.time()
    if wait > 0:
        time.sleep(wait)
    _osm_last[0] = time.time()
    q = '%s %s' % (name, ort) if ort else name
    try:
        arr = api_json(OSM_URL.format(q=urllib.parse.quote_plus(q)), {'User-Agent': 'KlimatfokusSkrapa/1.3 (privat bruk; kontakt via appens ägare)'})
    except Exception as e:
        st.update(status='fel', info=str(e)[:100])
        return ''
    site, n = '', 0
    for r in arr or []:
        nm = r.get('name') or (r.get('display_name') or '').split(',')[0]
        sim = name_sim(name, nm)
        if sim < 0.6:
            continue
        n += 1
        a, x = r.get('address') or {}, r.get('extratags') or {}
        road, hn = a.get('road', ''), a.get('house_number', '')
        city = a.get('city') or a.get('town') or a.get('village') or a.get('municipality') or ''
        if road and hn:
            street = '%s %s' % (road, hn)
            agg.add('adress', re.sub(r'\W+', '', (street + a.get('postcode', '')).lower()), street, 0.55 * sim, 'osm', '',
                    postnr=re.sub(r'\s', '', a.get('postcode', '')), ort=city)
        for tel in (x.get('phone'), x.get('contact:phone')):
            if tel:
                for disp, dig, _ in find_phones(tel):
                    agg.add('telefon', dig, disp, 0.55 * sim, 'osm', '')
        for em in (x.get('email'), x.get('contact:email')):
            if em:
                for e in find_emails(em):
                    agg.add('epost', e, e, 0.5 * sim, 'osm', '')
        w = x.get('website') or x.get('contact:website') or ''
        if w and not site and not is_directory(w):
            site = w if w.startswith('http') else 'https://' + w
    st.update(status='ok' if n else 'ingen träff', info='%d träff(ar) i OpenStreetMap' % n)
    return site


def gemini_lookup(name, ort, orgnr, key, agg, st):
    if not key:
        st.update(status='nyckel saknas', info='Lägg in Gemini API-nyckel i Inställningar')
        return ''
    prompt = ('Sök på webben efter det svenska företaget "%s"%s%s. Svara ENDAST med JSON utan förklaring: '
              '{"orgnr":"","adress":"gatuadress","postnr":"","ort":"","telefon":"","epost":"","hemsida":"","kontakter":[{"namn":"","roll":""}]}. '
              'Ta bara med uppgifter du faktiskt hittat på webben för just det här företaget (rätt ort). Lämna tom sträng om du inte hittat det. Gissa aldrig.'
              % (name, ' i %s' % ort if ort else '', ' (org.nr %s)' % orgnr if orgnr else ''))
    body = {'contents': [{'parts': [{'text': prompt}]}], 'tools': [{'google_search': {}}]}
    try:
        j = gemini_call(key, body, st)
    except Exception as e:
        st.update(status='fel', info=str(e)[:140])
        return ''
    if j is None:
        return ''
    try:
        cand = j['candidates'][0]
        txt = ''.join(p.get('text', '') for p in cand['content']['parts'])
        m = re.search(r'\{.*\}', txt, re.S)
        d = json.loads(m.group(0))
    except Exception:
        st.update(status='ingen träff', info='Gemini gav inget läsbart svar')
        return ''
    srcs = [c['web']['uri'] for c in (cand.get('groundingMetadata') or {}).get('groundingChunks', []) if c.get('web', {}).get('uri')]
    conf = 0.5 if srcs else 0.18   # utan webbkällor kan svaret vara påhittat
    url = srcs[0] if srcs else ''
    n = 0
    o = valid_orgnr(d.get('orgnr', ''))
    if o:
        agg.add('orgnr', o, o, conf + 0.1 if srcs else conf, 'gemini', url); n += 1
    if d.get('adress') and re.search(r'\d', str(d.get('adress'))):
        pz = re.sub(r'\s', '', str(d.get('postnr') or ''))
        agg.add('adress', re.sub(r'\W+', '', (str(d['adress']) + pz).lower()), str(d['adress']).strip(), conf, 'gemini', url, postnr=pz, ort=str(d.get('ort') or ''))
        n += 1
    for disp, dig, _ in find_phones(str(d.get('telefon') or '')):
        agg.add('telefon', dig, disp, conf, 'gemini', url); n += 1
    for e in find_emails(str(d.get('epost') or '')):
        agg.add('epost', e, e, conf, 'gemini', url); n += 1
    site = str(d.get('hemsida') or '').strip()
    if site and not is_directory(site):
        site = site if site.startswith('http') else 'https://' + site
        agg.add('hemsida', domain_of(site), site, conf * 0.8, 'gemini', url); n += 1
    else:
        site = ''
    for pp in (d.get('kontakter') or [])[:4]:
        nm = str((pp or {}).get('namn') or '').strip()
        if len(nm.split()) >= 2:
            agg.add('kontakter', nm.lower(), nm, conf * 0.7, 'gemini', url, roll=str(pp.get('roll') or ''), epost='', tel='')
            n += 1
    st.update(status='ok' if n else 'ingen träff', info='%d uppgift(er)%s' % (n, '' if srcs else ' – utan webbkällor, låg säkerhet'), url=url)
    return site


def directory_lookup(kind, req, agg, st, t0):
    """allabolag.se / merinfo.se"""
    if _down_until.get(kind, 0) > time.time():
        st.update(status='pausad', info='Blockerad nyligen – pausad')
        return ''
    name = clean_name(req['namn'])
    ort = req.get('ort') or req.get('kommun') or ''
    q = req['orgnr'] if valid_orgnr(req.get('orgnr', '')) else (name + ' ' + ort).strip()
    cand_pages = []
    json_hit = False
    for tmpl in SEARCH_URLS[kind]:
        url = tmpl.format(q=urllib.parse.quote_plus(q))
        try:
            final, text = http_get(url)
        except Blocked as e:
            _down_until[kind] = time.time() + BLOCK_PAUSE
            st.update(status='blockerad', info=str(e))
            return ''
        except Exception as e:
            st.update(status='fel', info=str(e)[:120])
            continue
        ex = extract_page(text, final, strict=True)
        # 1) företagsdata inbäddad i sökresultatet (JSON)
        for c in company_dicts(script_jsons(text)):
            if c['orgnr'] and c['name']:
                sim = name_sim(name, c['name'])
                if req.get('orgnr') and valid_orgnr(req['orgnr']) == c['orgnr']:
                    sim = max(sim, 0.95)
                if sim >= 0.55:
                    conf = 0.5 + 0.4 * sim
                    if ort and ort.lower() in (c['city'] or '').lower():
                        conf = min(0.95, conf + 0.08)
                    json_hit = True
                    agg.add('orgnr', c['orgnr'], c['orgnr'], conf, kind, final)
                    for disp, dig in c['phones']:
                        agg.add('telefon', dig, disp, conf * 0.8, kind, final)
                    for e in c['emails']:
                        agg.add('epost', e, e, conf * 0.8, kind, final)
                    if c['street']:
                        agg.add('adress', re.sub(r'\W+', '', (c['street'] + c['zip']).lower()), c['street'],
                                conf * 0.9, kind, final, postnr=c['zip'], ort=c['city'])
                    if c['website']:
                        agg.add('hemsida', domain_of(c['website']), c['website'], conf * 0.8, kind, final)
        # 2) länkar till företagssidor som liknar namnet
        for href, txt in ex['links']:
            if not href or not txt or len(txt) < 3:
                continue
            full = urllib.parse.urljoin(final, href).split('#')[0]
            if domain_of(full) != domain_of(final):
                continue
            if not re.search(r'/foretag|/f/|/company|/\d{10}|/org|/[a-z0-9\-]+/\d{6,}', full.lower()):
                continue
            sim = name_sim(name, txt)
            if sim >= 0.5:
                cand_pages.append((sim, full, txt))
        if cand_pages or json_hit:
            break
    cand_pages.sort(reverse=True)
    if not cand_pages:
        st.update(status='ok' if json_hit else 'ingen träff',
                  info='Träff i sökresultatet' if json_hit else 'Ingen matchande träff')
        return ''
    sim, page, txt = cand_pages[0]
    st.update(status='ok', info='Bästa träff: %s' % txt[:60], url=page)
    if now_left(t0) > 15:
        try:
            final, html_text = http_get(page)
            ex = extract_page(html_text, final, strict=True)
            conf = 0.5 + 0.4 * sim
            merge_extract(agg, ex, kind, final, conf / 0.7 if conf > 0.7 else 1.0, ort)
            om = re.search(r'/(\d{10})(?:/|$)', page)
            if om and valid_orgnr(om.group(1)):
                agg.add('orgnr', valid_orgnr(om.group(1)), valid_orgnr(om.group(1)), conf, kind, final)
            if ex['website']:
                agg.add('hemsida', domain_of(ex['website']), ex['website'], conf * 0.8, kind, final)
            return ex['website']
        except Blocked as e:
            _down_until[kind] = time.time() + BLOCK_PAUSE
            st.update(status='blockerad', info=str(e))
        except Exception as e:
            st.update(info=st.get('info', '') + ' (sidan kunde inte läsas: %s)' % str(e)[:60])
    return ''


def verify_site(name, ex, orgnr, ort):
    """0..1: stämmer sidan överens med företaget?"""
    toks = [t for t in norm_tokens(name) if len(t) >= 3 and t != 'brf']
    hay = ((ex['title'] + ' ' + ex['h1'] + ' ' + ex['text'][:6000])).lower()
    sc = 0.0
    if toks:
        sc += 0.6 * sum(1 for t in toks if t in hay) / len(toks)
    if orgnr and orgnr.replace('-', '') in hay.replace('-', '').replace(' ', ''):
        sc += 0.4
    if ort and ort.lower() in hay:
        sc += 0.15
    return min(sc, 1.0)


def enrich(req, sources=None, use_cache=True):
    t0 = time.time()
    name = clean_name(req.get('namn', ''))
    if not name:
        return {'ok': False, 'fel': 'namn saknas'}
    ort = (req.get('ort') or req.get('kommun') or '').strip()
    kommun = (req.get('kommun') or ort).strip()
    name, addr_in = split_name_addr(name)
    adress = (req.get('adress') or addr_in or '').strip()
    fast = is_fastighet(name)
    orgnr_in = valid_orgnr(req.get('orgnr', '')) or ''
    sources = [s for s in (sources or ALL_SOURCES) if s in ALL_SOURCES]
    key = hashlib.sha1(('|'.join([VERSION, name.lower(), orgnr_in, ort.lower(), adress.lower()] + sorted(sources))).encode('utf-8')).hexdigest()
    cache = load_cache()
    if use_cache and key in cache and time.time() - cache[key]['ts'] < CACHE_DAYS * 86400:
        r = dict(cache[key]['res'])
        r['cache'] = True
        return r
    keys = req.get('nycklar') or {}
    agg = Agg()
    stat = {s: {'id': s, 'namn': SOURCE_NAMES[s], 'status': 'av', 'info': 'Avstängd'} for s in ALL_SOURCES}
    if orgnr_in:
        agg.add('orgnr', orgnr_in, orgnr_in, 0.99, 'indata', '')
    hits = []
    q1 = '"%s" %s' % (name, ort) if ort else '"%s"' % name
    for kind in ('ddg', 'bing'):
        if kind in sources and now_left(t0) > 10:
            stat[kind].update(status='ok', info='')
            hits += [dict(h, via=kind) for h in run_search(kind, q1, stat[kind])]
    if 'brave' in sources and now_left(t0) > 10:
        stat['brave'].update(status='ok', info='')
        hits += [dict(h, via='brave') for h in brave_search(q1, keys.get('brave', ''), stat['brave'])]
    eng = 'bing' if 'bing' in sources else ('ddg' if 'ddg' in sources else '')
    # v2.0: få riktiga träffar -> sök en gång till utan citattecken (Bing tål fler sökningar)
    if eng and not fast and sum(1 for h in hits if not is_directory(h['url'])) < 3 and now_left(t0) > 18:
        hits += [dict(h, via=eng) for h in run_search(eng, ('%s %s' % (name, ort)).strip(), stat[eng])]
    # v2.0: fastighetsnamn och adresser -> leta upp ägare / bostadsrättsförening / förvaltare via adress och kommun
    site_name = name
    brf = is_brf(name)
    if eng and (fast or brf or (adress and not orgnr_in)):
        qs = []
        if adress:
            qs.append('"%s" %s' % (adress, ort or kommun))
        if fast:
            qs.append('"%s" %s fastighet' % (name, kommun or ort))
        if adress and not brf:
            qs.append('"%s" %s bostadsrättsförening' % (adress, ort or kommun))
        sm = re.match(r'[A-Za-zÅÄÖåäöé\- ]+', adress or '')
        street = sm.group(0).strip().lower() if sm else ''
        for q in qs:
            if now_left(t0) < 20:
                break
            for h in run_search(eng, q, stat[eng]):
                txt = h['title'] + ' ' + h['snippet']
                near = 1.0 if (street and street in txt.lower()) or (fast and name.lower() in txt.lower()) else 0.65
                if is_directory(h['url']) and near < 1:
                    continue
                for own, w in find_owners(txt):
                    agg.add('agare', re.sub(r'^bostadsrättsförening(?:en)?\b', 'brf', re.sub(r'^(?:hsb|riksbyggen)\s+', '', own.lower())), own, min(0.85, w * near), eng, h['url'])
                for disp, c in find_forvaltare(txt, h['url']):
                    agg.add('forvaltare', disp.lower(), disp, min(0.7, (0.35 * c + 0.1) * near), eng, h['url'])
        best = agg.out('agare', 1)
        if best and best[0]['konf'] >= 0.45:
            site_name = best[0]['v']
            stat[eng]['info'] = (stat[eng].get('info') or '') + ' · ägare/förening: %s' % site_name
            if now_left(t0) > 18:
                hits += [dict(h, via=eng) for h in run_search(eng, '"%s" %s' % (site_name, ort or kommun), stat[eng])]
            brf = brf or is_brf(site_name)
    if brf:
        q2 = '"%s" %s styrelse kontakt förvaltare' % (site_name, ort)
        for kind in ('ddg', 'bing'):
            if kind in sources and now_left(t0) > 25:
                hits += [dict(h, via=kind) for h in run_search(kind, q2, stat[kind])]
                break
        for h in hits:
            if max(name_sim(site_name, h['title']), name_sim(site_name, h['snippet'])) >= 0.5:
                for disp, c in find_forvaltare(h['title'] + ' ' + h['snippet'], h['url']):
                    agg.add('forvaltare', disp.lower(), disp, 0.45 * c + 0.1, h['via'], h['url'])
    website = ''
    dir_sites = []
    if 'osm' in sources and now_left(t0) > 10:
        stat['osm'].update(status='ok', info='')
        w = osm_lookup(name, ort, agg, stat['osm'])
        if w:
            dir_sites.append(w)
    if 'gemini' in sources and now_left(t0) > 10:
        stat['gemini'].update(status='ok', info='')
        w = gemini_lookup(name, ort, orgnr_in, keys.get('gemini', ''), agg, stat['gemini'])
        if w:
            dir_sites.append(w)
    for kind in ('allabolag', 'merinfo'):
        if kind in sources and now_left(t0) > 10:
            stat[kind].update(status='ok', info='')
            w = directory_lookup(kind, dict(req, namn=name, ort=ort, orgnr=orgnr_in), agg, stat[kind], t0)
            if w:
                dir_sites.append(w)
    org_now = (agg.out('orgnr', 1) or [{'v': ''}])[0]['v']
    # snippet-fynd (låg säkerhet)
    for h in hits:
        rel = max(name_sim(name, h['title']), name_sim(name, h['snippet']))
        if rel >= 0.5 and h['snippet']:
            for disp, dig, _ in find_phones(h['snippet']):
                agg.add('telefon', dig, disp, 0.28 * rel, h['via'], h['url'])
            for e in find_emails(h['snippet']):
                agg.add('epost', e, e, 0.28 * rel, h['via'], h['url'])
    # hemsida
    cands = {}
    for h in hits:
        if is_directory(h['url']):
            continue
        root = '%s://%s' % (urllib.parse.urlsplit(h['url']).scheme, urllib.parse.urlsplit(h['url']).netloc)
        sc = max(site_score(name, h['url'], h['title'], h['snippet']), site_score(site_name, h['url'], h['title'], h['snippet']) if site_name != name else 0)
        if root not in cands or sc > cands[root][0]:
            cands[root] = (sc, h['url'], root)
    for w in dir_sites:
        root = '%s://%s' % (urllib.parse.urlsplit(w).scheme, urllib.parse.urlsplit(w).netloc)
        sc = site_score(site_name, w, '', '') + 0.25
        if root not in cands or sc > cands[root][0]:
            cands[root] = (min(sc, 1.0), w, root)
    ranked = sorted(cands.values(), reverse=True)
    if 'sajt' in sources and ranked and ranked[0][0] >= 0.35:
        sc, found_url, root = ranked[0]
        stat['sajt'].update(status='ok', info='Provar %s (poäng %.2f)' % (domain_of(root), sc), url=root)
        pages = [root + '/']
        fetched = {}
        i = 0
        while i < len(pages) and i < 6 and now_left(t0) > 8:
            url = pages[i]
            i += 1
            try:
                if not robots_ok(url):
                    stat['sajt']['info'] += ' (robots.txt nekade %s)' % url[-30:]
                    continue
                final, html_text = http_get(url)
            except Blocked:
                stat['sajt'].update(status='blockerad', info='Sajten blockerade oss')
                break
            except Exception as e:
                if i == 1:
                    stat['sajt'].update(status='fel', info='Kunde inte öppna %s: %s' % (domain_of(root), str(e)[:60]))
                continue
            ex = extract_page(html_text, final)
            fetched[final] = ex
            if i == 1:
                v = max(verify_site(name, ex, org_now, ort), verify_site(site_name, ex, org_now, ort) if site_name != name else 0)
                if v < 0.3:
                    stat['sajt'].update(status='ingen träff', info='%s verkar inte vara rätt företag (matchning %.2f)' % (domain_of(root), v))
                    fetched = {}
                    break
                factor = 0.55 + 0.45 * v
                pages += [p for p in contact_links(ex['links'], final) if p not in pages]
                if len(pages) < 3:
                    pages += [root + p for p in ('/kontakt', '/kontakta-oss', '/om-oss', '/contact') if root + p not in pages]
                agg.add('hemsida', domain_of(root), root, min(0.92, 0.3 + 0.6 * max(sc, v)), 'sajt', root)
            merge_extract(agg, ex, 'sajt', final, factor, ort)
            if brf:
                for disp, c in find_forvaltare(ex['text'], final):
                    agg.add('forvaltare', disp.lower(), disp, min(0.9, c * factor), 'sajt', final)
                for e in ex['emails']:
                    if e.split('@')[0].lower() in ROLE_MAIL:
                        agg.add('epost', e, e, 0.25, 'sajt', final)
        if fetched:
            stat['sajt'].update(status='ok', info='%d sida(or) lästa på %s' % (len(fetched), domain_of(root)))
            dom = domain_of(root)
            # v2.0: e-post på företagets egen domän och vd/ägare/ordförande är oftast rätt
            agg.boost('epost', lambda k, e: k.split('@')[-1] == dom or k.split('@')[-1].endswith('.' + dom), 0.35)
            agg.boost('kontakter', lambda k, e: re.search(r'\b(vd|verkställande|ägare|delägare|ordförande|platschef|butikschef|fastighets)', (e.get('roll') or '').lower()) is not None, 0.25)
    elif 'sajt' in sources:
        stat['sajt'].update(status='ingen träff', info='Hittade ingen trolig hemsida i sökresultaten')
    bolag = None
    if 'bolagsverket' in sources:
        stat['bolagsverket'].update(status='ok', info='')
        org_bv = orgnr_in or (agg.out('orgnr', 1) or [{'v': ''}])[0]['v']
        bolag = bolagsverket_step(name, valid_orgnr(org_bv) or '', keys, agg, stat['bolagsverket'])
    res = {'ok': True, 'namn': name, 'tid': time.strftime('%Y-%m-%dT%H:%M:%S'), 'cache': False,
           'kallor': [stat[s] for s in ALL_SOURCES],
           'falt': {'orgnr': agg.out('orgnr', 3), 'adress': agg.out('adress', 3), 'telefon': agg.out('telefon', 4),
                    'epost': agg.out('epost', 4), 'hemsida': agg.out('hemsida', 2), 'kontakter': agg.out('kontakter', 5),
                    'forvaltare': agg.out('forvaltare', 2), 'agare': agg.out('agare', 3)},
           'brf': is_brf(site_name), 'fastighet': fast, 'sokt_som': site_name if site_name != name else '', 'bolag': bolag,
           'sek': round(time.time() - t0, 1)}
    # indata-orgnr är inget fynd
    res['falt']['orgnr'] = [o for o in res['falt']['orgnr'] if o['kallor'] != ['indata']]
    if res['ok'] and (any(res['falt'].values()) or bolag):
        cache[key] = {'ts': time.time(), 'res': res}
        save_cache()
    return res


# ------------------------------------------------------------ Bolagsverket
# API för värdefulla datamängder (gratis). Nycklar (client id/secret) fås via kundanmälan på bolagsverket.se.
BV_TOKEN_URL = os.environ.get('KF_BV_TOKEN', 'https://portal.api.bolagsverket.se/oauth2/token')
BV_API = os.environ.get('KF_BV_API', 'https://gw.api.bolagsverket.se/vardefulla-datamangder/v1')
_bv_tok = {}


class BvFel(Exception):
    pass


def _bv_open(req, timeout=20):
    """Alltid med certifikatkontroll – här skickas nycklar."""
    try:
        return urllib.request.urlopen(req, timeout=timeout, context=_ctx(True))
    except urllib.error.HTTPError:
        raise
    except (urllib.error.URLError, ssl.SSLError) as e:
        if 'CERTIFICATE_VERIFY_FAILED' in str(e):
            raise BvFel('Certifikatfel – på Mac: kör "Install Certificates.command" i mappen Program/Python 3.x och starta om skrapan.')
        raise BvFel('Ingen kontakt med Bolagsverket: %s' % str(e)[:80])


def bv_token(cid, sec, fresh=False):
    ck = hashlib.sha1(('%s:%s' % (cid, sec)).encode('utf-8')).hexdigest()
    t = _bv_tok.get(ck)
    if t and not fresh and t[1] > time.time() + 30:
        return t[0]
    data = urllib.parse.urlencode({'grant_type': 'client_credentials', 'scope': 'vardefulla-datamangder:read'}).encode()
    auth = base64.b64encode(('%s:%s' % (cid, sec)).encode('utf-8')).decode('ascii')
    req = urllib.request.Request(BV_TOKEN_URL, data=data, headers={
        'Authorization': 'Basic ' + auth, 'Content-Type': 'application/x-www-form-urlencoded',
        'Accept': 'application/json', 'User-Agent': 'KlimatfokusSkrapa/' + VERSION})
    try:
        r = _bv_open(req)
    except urllib.error.HTTPError as e:
        if e.code in (400, 401, 403):
            raise BvFel('Bolagsverket godkände inte nycklarna (client id/secret). Kontrollera att du klistrat in dem rätt.')
        raise BvFel('Bolagsverkets inloggning svarade %s' % e.code)
    j = json.loads(decode_body(r.read(200000), r.headers) or '{}')
    tok = j.get('access_token')
    if not tok:
        raise BvFel('Bolagsverket gav ingen åtkomstnyckel')
    _bv_tok[ck] = (tok, time.time() + int(j.get('expires_in') or 1800))
    return tok


def _bv_txt(v):
    """Plockar läsbar text ur ett block (klartext/beskrivning/namn) – tål olika format."""
    if isinstance(v, str):
        return v.strip()
    if isinstance(v, dict):
        for k in ('klartext', 'beskrivning', 'namn', 'text'):
            if isinstance(v.get(k), str) and v[k].strip():
                return v[k].strip()
        for k, x in v.items():
            if k in ('fel', 'dataproducent', 'kod'):
                continue
            t = _bv_txt(x)
            if t:
                return t
    if isinstance(v, list):
        for x in v:
            t = _bv_txt(x)
            if t:
                return t
    return ''


def _bv_has(v):
    """Sant om blocket innehåller faktiska uppgifter (inte bara fel/dataproducent)."""
    if isinstance(v, dict):
        return any(_bv_has(x) for k, x in v.items() if k not in ('fel', 'dataproducent'))
    if isinstance(v, list):
        return any(_bv_has(x) for x in v)
    return v not in (None, '', False)


def bv_parse(j):
    orgs = (j or {}).get('organisationer') or []
    if not orgs:
        return None
    o = orgs[0]
    b = lambda k: o.get(k) if isinstance(o.get(k), dict) else {}
    nr = re.sub(r'\D', '', str(b('organisationsidentitet').get('identitetsbeteckning') or ''))
    namn, lista = '', b('organisationsnamn').get('organisationsnamnLista') or []
    for n in lista:
        typ = json.dumps(n.get('organisationsnamntyp') or {}, ensure_ascii=False).upper()
        if n.get('namn') and ('FORETAGSNAMN' in typ or not namn):
            namn = n['namn']
            if 'FORETAGSNAMN' in typ:
                break
    form = b('organisationsform')
    pa = b('postadressOrganisation').get('postadress') or {}
    co = (pa.get('coAdress') or pa.get('careOf') or '').strip()
    gata = (pa.get('utdelningsadress') or '').strip()
    sni = [{'kod': str(x.get('kod') or '').strip(), 'txt': str(x.get('klartext') or '').strip()}
           for x in (b('naringsgrenOrganisation').get('sni') or []) if isinstance(x, dict) and str(x.get('kod') or '').strip()]
    avreg, pagar = '', ''
    for k, v in o.items():
        kl = k.lower()
        if 'avregistr' in kl and _bv_has(v):
            avreg = avreg or _bv_txt(v) or 'Avregistrerad'
        if ('pagande' in kl or 'avveckling' in kl or 'konkurs' in kl) and _bv_has(v):
            pagar = pagar or _bv_txt(v) or 'Pågående avveckling'
    verksam = str(b('verksamOrganisation').get('kod') or '').upper()
    if avreg:
        status, varn = 'Avregistrerad' + (' (%s)' % avreg if avreg != 'Avregistrerad' and len(avreg) < 60 else ''), True
    elif pagar:
        status, varn = pagar[:60], True
    else:
        status, varn = 'Registrerad', False
    return {'orgnr': nr[:6] + '-' + nr[6:] if len(nr) == 10 else nr, 'namn': namn,
            'form': form.get('klartext') or form.get('kod') or '', 'status': status, 'varning': varn,
            'verksam': {'JA': 'ja', 'NEJ': 'nej'}.get(verksam, ''), 'sni': sni[:5],
            'besk': _bv_txt(b('verksamhetsbeskrivning'))[:300],
            'adress': {'co': co, 'gata': gata, 'postnr': re.sub(r'\D', '', str(pa.get('postnummer') or '')),
                       'ort': (pa.get('postort') or '').strip()}}


def bv_lookup(orgnr, cid, sec):
    """Returnerar dict (se bv_parse) eller None om org.nr inte finns. Kastar BvFel."""
    d = re.sub(r'\D', '', orgnr or '')
    if len(d) == 12:
        d = d[2:]
    if len(d) != 10:
        raise BvFel('Ogiltigt org.nr')
    for attempt in (0, 1):
        tok = bv_token(cid, sec, fresh=bool(attempt))
        req = urllib.request.Request(BV_API + '/organisationer', data=json.dumps({'identitetsbeteckning': d}).encode('utf-8'),
                                     headers={'Authorization': 'Bearer ' + tok, 'Content-Type': 'application/json',
                                              'Accept': 'application/json', 'User-Agent': 'KlimatfokusSkrapa/' + VERSION})
        try:
            r = _bv_open(req)
        except urllib.error.HTTPError as e:
            if e.code == 401 and not attempt:
                continue
            if e.code in (400, 404):
                return None
            if e.code == 429:
                raise BvFel('Bolagsverket: för många anrop just nu – vänta en stund')
            raise BvFel('Bolagsverket svarade %s' % e.code)
        return bv_parse(json.loads(decode_body(r.read(2_000_000), r.headers) or '{}'))
    raise BvFel('Bolagsverket godkände inte åtkomsten')


def bolagsverket_step(name, orgnr, keys, agg, st):
    cid, sec = (keys.get('bvId') or '').strip(), (keys.get('bvSecret') or '').strip()
    if not (cid and sec):
        st.update(status='nyckel saknas', info='Lägg in Bolagsverkets client id och secret i Inställningar')
        return None
    if not orgnr:
        st.update(status='ingen träff', info='Inget org.nr att slå upp – lägg in det på kunden eller låt allabolag/sajten hitta det')
        return None
    try:
        bv = bv_lookup(orgnr, cid, sec)
    except BvFel as e:
        st.update(status='fel', info=str(e))
        return None
    except Exception as e:
        st.update(status='fel', info=str(e)[:100])
        return None
    if not bv:
        st.update(status='ingen träff', info='Bolagsverket känner inte till org.nr %s' % orgnr)
        return {'orgnr': orgnr, 'saknas': True, 'status': 'Finns inte hos Bolagsverket', 'varning': True}
    sim = name_sim(name, bv['namn']) if bv['namn'] else 0
    bv['namnMatch'] = round(sim, 2)
    agg.add('orgnr', orgnr, orgnr, 0.97 if sim >= 0.5 else 0.35, 'bolagsverket', '')
    a = bv['adress']
    if a['gata'] and a['postnr']:
        boxlik = bool(a['co']) or bool(re.match(r'(box|postbox|c/o)\b', a['gata'], re.I))
        agg.add('adress', re.sub(r'\W+', '', (a['gata'] + a['postnr']).lower()), a['gata'],
                (0.3 if boxlik else 0.6) * (1 if sim >= 0.5 else 0.5), 'bolagsverket', '', postnr=a['postnr'], ort=a['ort'])
    if is_brf(name or bv['namn']):
        for disp, c in find_forvaltare(a['co'] + ' ' + a['gata']):
            agg.add('forvaltare', disp.lower(), disp, 0.85, 'bolagsverket', '')
    st.update(status='ok', info='%s · %s%s' % (bv['form'] or 'organisation', bv['status'],
                                               '' if sim >= 0.5 else ' · OBS: namnet hos Bolagsverket är "%s"' % bv['namn']))
    return bv


# ------------------------------------------------------------------ cache
def load_cache():
    global _cache
    with _lock:
        if _cache is None:
            try:
                with open(CACHE_FILE, 'r', encoding='utf-8') as f:
                    _cache = json.load(f)
            except Exception:
                _cache = {}
        return _cache


def save_cache():
    with _lock:
        try:
            tmp = CACHE_FILE + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as f:
                json.dump(_cache, f, ensure_ascii=False)
            os.replace(tmp, CACHE_FILE)
        except Exception:
            pass


# -------------------------------------------------------------- HTTP-server
TILLATNA = ('https://klimatfokus.netlify.app', 'https://klimatfokusstockholm.se', 'https://www.klimatfokusstockholm.se')


def origin_allowed(o):
    if o is None or o == 'null':
        return True
    if o.startswith('file://') or o in TILLATNA:
        return True
    try:
        h = urllib.parse.urlsplit(o).hostname or ''
    except Exception:
        return False
    return h in ('localhost', '127.0.0.1')


class Handler(BaseHTTPRequestHandler):
    server_version = 'KlimatfokusSkrapa/' + VERSION

    def log_message(self, fmt, *args):
        pass

    def _cors(self):
        o = self.headers.get('Origin')
        self.send_header('Access-Control-Allow-Origin', o if o else '*')
        self.send_header('Vary', 'Origin')
        self.send_header('Access-Control-Allow-Headers', 'content-type')
        self.send_header('Access-Control-Allow-Methods', 'GET, POST, OPTIONS')
        self.send_header('Access-Control-Allow-Private-Network', 'true')

    def _send(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode('utf-8')
        self.send_response(code)
        self._cors()
        self.send_header('Content-Type', 'application/json; charset=utf-8')
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_OPTIONS(self):
        if not origin_allowed(self.headers.get('Origin')):
            return self._send(403, {'ok': False, 'fel': 'origin nekad'})
        self.send_response(204)
        self._cors()
        self.send_header('Content-Length', '0')
        self.end_headers()

    def do_GET(self):
        if not origin_allowed(self.headers.get('Origin')):
            return self._send(403, {'ok': False, 'fel': 'origin nekad'})
        if self.path.startswith('/ping'):
            down = {k: int(v - time.time()) for k, v in _down_until.items() if v > time.time()}
            return self._send(200, {'ok': True, 'version': VERSION, 'kallor': ALL_SOURCES, 'pausade': down, 'ssl_fallback': SSL_STATE['fallback'],
                                    'cache': len(load_cache())})
        self._send(404, {'ok': False})

    def do_POST(self):
        if not origin_allowed(self.headers.get('Origin')):
            return self._send(403, {'ok': False, 'fel': 'origin nekad'})
        try:
            n = int(self.headers.get('Content-Length') or 0)
            req = json.loads(self.rfile.read(n).decode('utf-8') or '{}')
        except Exception:
            return self._send(400, {'ok': False, 'fel': 'ogiltig JSON'})
        if self.path.startswith('/enrich'):
            with _work:
                try:
                    r = enrich(req, req.get('kallor'), use_cache=not req.get('ny'))
                except Exception as e:
                    r = {'ok': False, 'fel': 'internt fel: %s' % e}
            return self._send(200, r)
        if self.path.startswith('/bolagsverket'):
            k = req.get('nycklar') or {}
            cid, sec = (k.get('bvId') or '').strip(), (k.get('bvSecret') or '').strip()
            if not (cid and sec):
                return self._send(200, {'ok': False, 'fel': 'Bolagsverkets nycklar saknas'})
            try:
                if req.get('test') and not req.get('orgnr'):
                    bv_token(cid, sec, fresh=True)
                    return self._send(200, {'ok': True, 'bolag': None})
                org = valid_orgnr(req.get('orgnr', ''))
                if not org:
                    return self._send(200, {'ok': False, 'fel': 'Ogiltigt org.nr'})
                bv = bv_lookup(org, cid, sec)
                if bv and req.get('namn'):
                    bv['namnMatch'] = round(name_sim(req['namn'], bv['namn']), 2) if bv['namn'] else 0
                return self._send(200, {'ok': True, 'bolag': bv or {'orgnr': org, 'saknas': True, 'status': 'Finns inte hos Bolagsverket', 'varning': True}})
            except BvFel as e:
                return self._send(200, {'ok': False, 'fel': str(e)})
            except Exception as e:
                return self._send(200, {'ok': False, 'fel': 'internt fel: %s' % e})
        if self.path.startswith('/rensa-pausade'):
            _down_until.clear()
            return self._send(200, {'ok': True})
        self._send(404, {'ok': False})


def serve(port):
    srv = ThreadingHTTPServer(('127.0.0.1', port), Handler)
    print('=' * 62)
    print(' Klimatfokus Skrapa v%s' % VERSION)
    print(' Körs på http://127.0.0.1:%d  – låt det här fönstret vara öppet.' % port)
    print(' Gå tillbaka till appen och tryck "Testa anslutning".')
    print(' Stäng av med Ctrl+C. Cache: %s' % CACHE_FILE)
    print('=' * 62)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print('\nAvslutad.')


def skapa_startfil(katalog=None):
    """Skapar en fil man kan dubbelklicka på. Mac: starta_skrapan.command, Windows: starta_skrapan.bat."""
    kat = katalog or os.path.dirname(os.path.abspath(__file__))
    py = os.path.basename(os.path.abspath(__file__))
    if sys.platform == 'win32':
        fn = os.path.join(kat, 'starta_skrapan.bat')
        with open(fn, 'w', encoding='utf-8', newline='') as f:
            f.write('@echo off\r\nchcp 65001 >nul\r\ncd /d "%~dp0"\r\npy ' + py + ' || python ' + py + '\r\npause\r\n')
    else:
        fn = os.path.join(kat, 'starta_skrapan.command')
        with open(fn, 'w', encoding='utf-8', newline='') as f:
            f.write('#!/bin/bash\ncd "$(dirname "$0")"\necho "Startar Klimatfokus Skrapa ... (stäng fönstret för att avsluta)"\n'
                    'if command -v python3 >/dev/null 2>&1; then\n  python3 "' + py + '"\nelse\n'
                    '  echo "Python 3 saknas. Ladda ner det från python.org/downloads"\n  open https://www.python.org/downloads/\nfi\n'
                    'echo\nread -p "Tryck Enter för att stänga"\n')
        os.chmod(fn, 0o755)
    print('Klart! Dubbelklicka på:', fn)
    print('Tips: dra filen till Dock eller skrivbordet så har du den nära till hands.')


def main():
    try:
        sys.stdout.reconfigure(encoding='utf-8')
    except Exception:
        pass
    ap = argparse.ArgumentParser(description='Klimatfokus Skrapa')
    ap.add_argument('--port', type=int, default=PORT)
    ap.add_argument('--test', metavar='FÖRETAG', help='Slå upp ett företag och skriv ut resultatet')
    ap.add_argument('--ort', default='')
    ap.add_argument('--orgnr', default='')
    ap.add_argument('--kallor', default=','.join(ALL_SOURCES), help='ddg,bing,brave,osm,gemini,allabolag,merinfo,sajt,bolagsverket')
    ap.add_argument('--bv', default=os.environ.get('KF_BV', ''), help='Bolagsverket CLIENTID:SECRET (för --test)')
    ap.add_argument('--ny', action='store_true', help='ignorera cache')
    ap.add_argument('--sakert', action='store_true', help='kräv giltiga certifikat (ingen reservlösning)')
    ap.add_argument('--startfil', action='store_true', help='skapa en dubbelklicksfil för att starta skrapan (Mac/Linux/Windows)')
    a = ap.parse_args()
    SSL_STATE['strict'] = a.sakert
    if a.startfil:
        skapa_startfil()
        return
    if a.test:
        bvk = dict(zip(('bvId', 'bvSecret'), a.bv.split(':', 1))) if ':' in a.bv else {}
        r = enrich({'namn': a.test, 'ort': a.ort, 'orgnr': a.orgnr, 'nycklar': bvk}, a.kallor.split(','), use_cache=not a.ny)
        print(json.dumps(r, ensure_ascii=False, indent=1))
        print('\nKÄLLSTATUS:')
        for k in r.get('kallor', []):
            print(' - %-16s %-12s %s' % (k['namn'], k['status'], k.get('info', '')))
        return
    serve(a.port)


if __name__ == '__main__':
    main()
