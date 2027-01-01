#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
# 1-Command Live Public-Web Proof for weiyangzen/vura (Vura v7.0 Zero-Cargo).
set -euo pipefail
for _d in /opt/homebrew/opt/openssl@3/bin /usr/local/opt/openssl@3/bin /opt/homebrew/bin; do [ -d "$_d" ] && export PATH="$_d:$PATH"; done
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BUNDLE_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
VURA_BIN="$BUNDLE_DIR/bin/vura-7.0.0-darwin-arm64"; OUT_JSON=""
while [[ $# -gt 0 ]]; do case "$1" in --vura-bin) VURA_BIN="$2"; shift 2 ;; --out) OUT_JSON="$2"; shift 2 ;; -h|--help) echo "Usage: $0 [--vura-bin BIN] [--out FILE]"; exit 0 ;; *) exit 2 ;; esac; done
[[ -x "$VURA_BIN" ]] || { echo "ERROR: missing executable $VURA_BIN" >&2; exit 1; }
bash "$SCRIPT_DIR/zero_phone_home_check.sh" --self-test
if [[ "$(uname -s)" == "Darwin" ]]; then
  OTOOL_OUT="$(otool -L "$VURA_BIN")"
  if grep -Eqi 'WebKit|JavaScriptCore|Chromium Embedded Framework|libcef|homebrew' <<<"$OTOOL_OUT"; then echo "FAIL: forbidden dylib" >&2; exit 1; fi
  ENT_XML="$(codesign -d --entitlements - --xml "$VURA_BIN" 2>/dev/null || true)"
  python3 -c 'import plistlib,sys; s=sys.argv[1]; i=s.find("<?xml"); d=plistlib.loads(s[i:].encode()) if i>=0 else {}; sys.exit(0 if d.get("com.apple.security.cs.allow-jit") is not True else 1)' "$ENT_XML"
fi
SELF_OUT="$(bash "$SCRIPT_DIR/zero_phone_home_check.sh" --exec "$VURA_BIN" self-test)"
python3 - "$VURA_BIN" "$SCRIPT_DIR/v7_public_oracle.json" "$SCRIPT_DIR/zero_phone_home_check.sh" "$SELF_OUT" "$OUT_JSON" <<'PYEOF'
import json, os, ssl, subprocess, sys, time, urllib.request, uuid
from pathlib import Path
vbin, ora_p, zph, self_out, out_p = sys.argv[1], Path(sys.argv[2]), sys.argv[3], sys.argv[4], sys.argv[5]
assert 'vra7_cli_selftest_ok' in self_out and 'zero_appkit=true' in self_out and 'vault_118=ok' in self_out, self_out
bsize = os.path.getsize(vbin); assert 0 < bsize <= 3500000, bsize
ora = json.loads(ora_p.read_text(encoding='utf-8'))
assert ora['vura_cli_max_bytes'] == 3500000 and ora['spdx_gpl_agpl_allowed'] == 0
c_q = json.loads(subprocess.check_output(['bash', zph, '--exec', vbin, 'classify', 'zero cargo browser'], text=True))
assert c_q['url'].startswith('https://www.google.com/search?q='), c_q
c_l = json.loads(subprocess.check_output(['bash', zph, '--exec', vbin, 'classify', 'localhost:8080'], text=True))
assert c_l['url'].startswith('http://localhost:8080'), c_l
v_r = subprocess.run(['bash', zph, '--exec', vbin, 'classify', 'vault://secret'], capture_output=True, text=True)
assert v_r.returncode == 118, v_r.returncode
run_uuid = uuid.uuid4().hex; results = []; ctx = ssl.create_default_context()
for item in ora['public_proof_sites']:
    cl = json.loads(subprocess.check_output(['bash', zph, '--exec', vbin, 'classify', item['input']], text=True))
    u = cl['url']; assert u.startswith('https://'), cl; sep = '&' if '?' in u else '?'; t0 = time.monotonic()
    req = urllib.request.Request(f'{u}{sep}vura_proof={run_uuid}', headers={'User-Agent': 'Vura/7.0.0'})
    with urllib.request.urlopen(req, timeout=20, context=ctx) as resp:
        body = resp.read(262144).decode('utf-8', errors='replace'); status = resp.status
    assert status == 200 and item['needle'] in body, (item['id'], status)
    results.append({'id': item['id'], 'classified_url': u, 'status': status, 'tls_verified': True, 'bytes': len(body), 'elapsed_ms': round((time.monotonic()-t0)*1000.0, 2)})
rep = {'schema': 'vura.v70.public_web_proof.v1', 'status': 'PASS', 'run_uuid': run_uuid, 'binary_bytes': bsize, 'offline_selftest_confined': self_out.strip(), 'vault_blocked_rc': v_r.returncode, 'live_public_sites': results, 'offline_mocks_used': False}
if out_p: Path(out_p).write_text(json.dumps(rep, indent=2) + '\n', encoding='utf-8')
print(json.dumps(rep))
PYEOF
