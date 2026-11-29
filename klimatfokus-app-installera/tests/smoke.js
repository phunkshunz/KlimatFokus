// Klimatfokus – röktest. Körs före varje ny version:  node tests/smoke.js  (kräver Playwright + Chrome)
// Kontrollerar att appen startar utan fel och att de viktigaste delarna räknar rätt.
const { chromium } = require('playwright');
const path = require('path'), fs = require('fs'), os = require('os');
const src = path.join(__dirname, '..', 'index.html'), tmp = path.join(os.tmpdir(), 'kf-smoke.html');
fs.copyFileSync(src, tmp);
let fails = 0; const ok = (c, t) => { console.log((c ? '✅ ' : '❌ ') + t); if (!c) fails++ };
(async () => {
  const b = await chromium.launch({ executablePath: process.env.CHROME || '/usr/bin/google-chrome', args: ['--no-sandbox'] });
  for (const vp of [{ width: 1280, height: 900 }, { width: 390, height: 844 }]) {
    const pg = await b.newPage({ viewport: vp }); const errs = [];
    pg.on('pageerror', e => errs.push(e.message)); pg.on('console', m => { if (m.type() === 'error' && !/net::|Failed to load resource/.test(m.text())) errs.push(m.text()) });
    await pg.goto('file://' + tmp);
    await pg.waitForFunction(() => window.__KF_READY && document.getElementById('view').dataset.ok, null, { timeout: 20000 });
    const r = await pg.evaluate(async () => {
      const o = {}; Object.assign(S.settings, { orgnr: '5591234567', adress: 'Kylvägen 3', postnr: '12345', ort: 'Stockholm', tel: '070-1234567', bankgiro: '123-4567', tekniker: 'Test' });
      S.customers.push({ id: 'p1', typ: 'privat', namn: 'Anna Privat', adress: 'Villagatan 5', postnr: '13140', ort: 'Nacka', orgnr: '198001011234', aggregat: [{ id: 'a1', namn: 'VP', gas: 'R32', mangd: 2.4 }] },
        { id: 'f1', typ: 'foretag', namn: 'Butik AB', adress: 'Industrig 1', postnr: '11111', ort: 'Stockholm', orgnr: '5560000000', aggregat: [{ id: 'a2', namn: 'Frys', gas: 'R404A', mangd: 12 }, { id: 'a3', namn: 'Kyl', gas: 'R449A', mangd: 8 }] });
      o.tabs = TABS.map(t => { try { S.ui.tab = t[0]; render(); return '' } catch (e) { return t[0] + ':' + e.message } }).filter(Boolean);
      // fakturamatte
      const c1 = calc({ rows: [{ t: 'Arbete', q: 2, u: 'h', p: 1000, arb: true }, { t: 'Material', q: 1, u: 'st', p: 500 }], rot: true });
      o.calc = [c1.netto, c1.moms, c1.brutto, c1.rot, c1.att];
      // timpris efter kundtyp
      openInvoice('p1'); PICK.row('arbete'); o.tpPriv = M.draft.rows[0].p; closeModal();
      openInvoice('f1'); PICK.row('arbete'); PICK.row('lk'); o.tpFtg = M.draft.rows[0].p; o.lk = M.draft.rows.slice(1).map(r => r.q + 'x' + r.p).join(','); closeModal();
      // dokument
      o.docs = ['faktura', 'offert', 'kontroll', 'fgas'].map(k => { try { const h = k === 'kontroll' ? kontrollSheet(custById('f1'), '') : k === 'fgas' ? fgSheet(custById('f1'), ynow()) : k === 'offert' ? offertSheet(custById('p1'), { nr: 'O1', datum: today(), giltig: 30, rows: [{ t: 'A', q: 1, u: 'h', p: 1000, arb: true }] }) : sheetHTML({ typ: 'faktura', nummer: 'T1', datum: today(), forfaller: addDays(today(), 30), utfort: today(), villkor: 30, kund: custById('p1'), sal: S.settings, rot: true, calc: calc({ rows: [{ t: 'A', q: 1, u: 'h', p: 1000, arb: true }], rot: true }), ocr: '100' }); return h.length > 500 ? '' : k + ': kort' } catch (e) { return k + ': ' + e.message } }).filter(Boolean);
      o.gwp = kontrollSheet(custById('f1'), '').includes('GWP ≥ 2500');
      // bokföring
      S.verifikat.push({ id: 'v1', vnr: bokNext('M', today()), datum: today(), text: 'Test', rader: [{ konto: '5410', d: 100, k: 0 }, { konto: '1930', d: 0, k: 100 }] });
      o.balans = Math.abs(bokBalans(ynow()).diff) < 1; o.sie = sieText({ ...BOK_D, ar: ynow() }).text.includes('#RAR 0');
      // räkenskapsår
      S.settings.rakStart = '05-01'; o.rak = rakKey('2026-03-01') === '2025' && rakRange('2025').til === '2026-04-30'; S.settings.rakStart = '01-01';
      // skrapans bortval, matchning, systemdok
      o.match = kjMatch('ahlsell bromma')[0].p.namn === 'Ahlsell Bromma';
      o.sysdok = sysdokSheet().includes('Verifikationsserier');
      o.ackStd = newRisk({aggregat:[]}).ackNamn.includes('2626');
      { const d={...newRisk({aggregat:[]}),p:25,V:4,ack:false}; const a=riskEval(d).lev; d.p=2; d.V=10; const b2=riskEval(d).lev; d.medium='Vätska'; d.p=25; o.risk=[a,b2,riskEval(d).lev].join(','); }
      o.gas = gasPris('R410A') > 0 && gasPris('R32') > 0;
      return o });
    const tag = vp.width < 500 ? ' (mobil)' : ' (dator)';
    ok(!r.tabs.length, 'alla flikar ritas' + tag + (r.tabs.length ? ': ' + r.tabs : ''));
    ok(JSON.stringify(r.calc) === JSON.stringify([2500, 625, 3125, 750, 2375]), 'faktura: moms och ROT räknas rätt ' + JSON.stringify(r.calc));
    ok(r.tpPriv === 1050 && r.tpFtg === 1250, 'timpris efter kundtyp (privat ' + r.tpPriv + ', företag ' + r.tpFtg + ')');
    ok(r.lk === '1x2500,1x1500', 'läckagekontroll första + extra aggregat (' + r.lk + ')');
    ok(!r.docs.length, 'dokument ritas' + (r.docs.length ? ': ' + r.docs : ''));
    ok(r.gwp, 'varning för GWP ≥ 2500 i kontrollrapport');
    ok(r.balans && r.sie, 'balansräkningen går ihop och SIE-filen skapas');
    ok(r.rak, 'brutet räkenskapsår räknas rätt');
    ok(r.match, 'Kör till hittar grossist');
    ok(r.sysdok, 'systemdokumentation skapas');
    ok(r.ackStd, 'riskbedömning: Frigotech är förvalt kontrollorgan');
    ok(r.risk==='bad,ok,ok', 'riskbedömning: kväve 25 bar/4 l kräver ackrediterat organ, 2 bar/10 l undantag, vätska ok');
    ok(r.gas, 'köldmedium har aldrig pris 0');
    ok(!errs.length, 'inga JS-fel' + tag + (errs.length ? ': ' + errs.slice(0, 3).join(' | ') : ''));
    await pg.close();
  }
  const hdr = fs.readFileSync(path.join(__dirname, '..', '_headers'), 'utf8');
  ok(/microphone=\(self\)/.test(hdr) && /geolocation=\(self\)/.test(hdr), '_headers tillåter mikrofon och plats');
  const sw = fs.readFileSync(path.join(__dirname, '..', 'sw.js'), 'utf8'), html = fs.readFileSync(src, 'utf8');
  const v = (html.match(/APPV='([^']+)'/) || [])[1]; ok(v && sw.includes("kf-" + v), 'sw.js-version följer appversionen (' + v + ')');
  ok(!fs.existsSync(path.join(__dirname, '..', 'klimatfokus_skrapa_cache.json')) || fs.readFileSync(path.join(__dirname, '..', '.gitignore'), 'utf8').includes('klimatfokus_skrapa_cache.json'), 'skrapans cache hålls utanför repot');
  await b.close(); console.log(fails ? `\n${fails} FEL – släpp inte versionen` : '\nAllt ok'); process.exit(fails ? 1 : 0);
})();
