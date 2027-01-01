#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
# 1-Command Live Public-Web Proof for weiyangzen/vura (Vura v6.0 Zero-Cargo).
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BUNDLE_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
VURA_BIN="$BUNDLE_DIR/bin/vura-6.0.0-darwin-arm64"; OUT_JSON=""
while [[ $# -gt 0 ]]; do
  case "$1" in --vura-bin) VURA_BIN="$2"; shift 2 ;; --out) OUT_JSON="$2"; shift 2 ;; -h|--help) echo "Usage: $0 [--vura-bin BIN] [--out FILE]"; exit 0 ;; *) exit 2 ;; esac
done
[[ -x "$VURA_BIN" ]] || { echo "ERROR: missing executable $VURA_BIN" >&2; exit 1; }
bash "$SCRIPT_DIR/zero_phone_home_check.sh" --self-test
if [[ "$(uname -s)" == "Darwin" ]]; then
  OTOOL_OUT="$(otool -L "$VURA_BIN")"
  if grep -Eqi 'WebKit|JavaScriptCore|Chromium Embedded Framework|libcef|homebrew' <<<"$OTOOL_OUT"; then echo "FAIL: forbidden dylib" >&2; exit 1; fi
  if codesign -d --entitlements :- "$VURA_BIN" 2>/dev/null | grep -qi 'allow-jit'; then echo "FAIL: allow-jit set" >&2; exit 1; fi
fi
SELF_JSON="$(bash "$SCRIPT_DIR/zero_phone_home_check.sh" --exec "$VURA_BIN" self-test --json)"
python3 - "$VURA_BIN" "$SCRIPT_DIR/v6_bar_abc_oracle.json" "$SELF_JSON" "$OUT_JSON" <<'PYEOF'
import json, os, subprocess, sys, tempfile, uuid
from pathlib import Path
vbin, ora_p, self_j, out_p = sys.argv[1], Path(sys.argv[2]), json.loads(sys.argv[3]), sys.argv[4]
assert self_j['ok'] is True and self_j['rwx_regions'] == 0 and self_j['sizeof_jsvalue'] == 16 and self_j['vuro_aot'] == 1
ora = json.loads(ora_p.read_text(encoding='utf-8'))
assert ora['bar_a_public_top20']['total_sites'] == 20
run_uuid = uuid.uuid4().hex
targets = [
    ('hn_frontpage', f'https://news.ycombinator.com/?vura_proof={run_uuid}', 'Hacker News'),
    ('wikipedia_mach_kernel', f'https://en.wikipedia.org/wiki/Mach_(kernel)?vura_proof={run_uuid}', 'Mach'),
    ('iana_root_db', f'https://www.iana.org/domains/root/db?vura_proof={run_uuid}', 'Top-Level Domains'),
    ('openbsd_man_form', f'https://man.openbsd.org/?query=pledge&vura_proof={run_uuid}', 'pledge'),
]
results = []
with tempfile.TemporaryDirectory() as td:
    for sid, url, needle in targets:
        bf = Path(td) / f'{sid}.html'
        r = subprocess.run([vbin, 'fetch', url, '--json', '--out', str(bf)], capture_output=True, text=True, check=True, timeout=30)
        meta = json.loads(r.stdout.strip().splitlines()[-1])
        body = bf.read_text(encoding='utf-8', errors='replace')
        assert meta['ok'] is True and meta['status'] == 200 and meta['tls_verified'] is True and needle in body, f'{sid} failed: {meta}'
        row_cnt = body.count('<tr') if sid == 'iana_root_db' else 0
        if sid == 'iana_root_db': assert row_cnt >= 1500, f'iana rows {row_cnt} < 1500'
        results.append({'id': sid, 'status': meta['status'], 'tls_verified': meta['tls_verified'], 'bytes': meta['bytes'], 'elapsed_ms': meta['elapsed_ms'], 'rows': row_cnt})
    ax = subprocess.run([vbin, 'axtree', f'https://news.ycombinator.com/?vura_ax={run_uuid}'], capture_output=True, text=True, check=True, timeout=30).stdout
    md = subprocess.run([vbin, 'markdown', f'https://en.wikipedia.org/wiki/Mach_(kernel)?vura_md={run_uuid}'], capture_output=True, text=True, check=True, timeout=30).stdout
    assert len(ax) > 200 and len(md) > 200
rep = {'schema': 'vura.v60.public_web_proof.v1', 'status': 'PASS', 'run_uuid': run_uuid, 'binary_bytes': os.path.getsize(vbin), 'offline_selftest_confined': self_j, 'live_public_sites': results, 'axtree_bytes': len(ax), 'markdown_bytes': len(md), 'offline_mocks_used': False}
if out_p: Path(out_p).write_text(json.dumps(rep, indent=2) + '\n', encoding='utf-8')
print(json.dumps(rep))
PYEOF
