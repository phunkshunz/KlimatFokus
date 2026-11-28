# Tester

Kör före varje ny version (kräver Node, Playwright och Google Chrome):

    node tests/smoke.js

Testet startar appen i dator- och mobilstorlek och kontrollerar flikar, fakturamatte, ROT, timpriser,
läckagekontroll, dokument, bokföring, räkenskapsår, Kör till, systemdokumentation och att _headers
tillåter mikrofon och plats. Ett enda ❌ betyder: släpp inte versionen.
