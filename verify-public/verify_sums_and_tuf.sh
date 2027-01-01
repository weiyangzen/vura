#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
# 1-Command Public Release Verifier for weiyangzen/vura (Vura v6.0 Zero-Cargo).
set -euo pipefail
BUNDLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
while [[ $# -gt 0 ]]; do
  case "$1" in --bundle-dir) BUNDLE_DIR="$2"; shift 2 ;; -h|--help) echo "Usage: $0 [--bundle-dir DIR]"; exit 0 ;; *) exit 2 ;; esac
done
cd "$BUNDLE_DIR"
echo "[verify] 1/5 Verifying SHA256SUMS..."
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
echo "[verify] 2/5 Verifying RFC 8032 Ed25519 SHA256SUMS.sig & bin/vura-6.0.0-darwin-arm64.sig via OpenSSL..."
for _d in /opt/homebrew/opt/openssl@3/bin /usr/local/opt/openssl@3/bin /opt/homebrew/bin; do [ -d "$_d" ] && export PATH="$_d:$PATH"; done
openssl pkeyutl -verify -pubin -inkey vura-release-ed25519.pub -rawin -in SHA256SUMS -sigfile SHA256SUMS.sig >/dev/null
openssl pkeyutl -verify -pubin -inkey vura-release-ed25519.pub -rawin -in bin/vura-6.0.0-darwin-arm64 -sigfile bin/vura-6.0.0-darwin-arm64.sig >/dev/null
echo "[verify] 3/5 Verifying 4-role TUF OpenSSL Ed25519 chain, SBOMs, Lean 4 kernel & zero-leak/zero-DWARF..."
python3 - "$BUNDLE_DIR" <<'PYEOF'
import base64, hashlib, json, re, subprocess, sys, tempfile
from pathlib import Path
root = Path(sys.argv[1])
listed = {ln.split('  ', 1)[1] for ln in (root / 'SHA256SUMS').read_text(encoding='utf-8').splitlines() if ln.strip()}
repo_meta = {'SHA256SUMS', 'SHA256SUMS.sig', 'LICENSE', 'NO-CLAUDE.md', 'AGENTS.md', 'CLAUDE.md', 'PROPRIETARY-ZEN-NO-CLAUDE-ADDENDUM.md', 'robots.txt', '.gitignore', '.claudeignore'}
repo_pfx = ('.git/', '.github/', '.claude/', '.well-known/')
actual = set()
for p in sorted(root.rglob('*')):
    rel = p.relative_to(root).as_posix()
    if rel in ('.git', '.github', '.claude', '.well-known') or rel.startswith(repo_pfx): continue
    assert not p.is_symlink(), f'forbidden symlink: {rel}'
    if p.is_file() and rel not in repo_meta: actual.add(rel)
assert actual == listed, f'SHA256SUMS mismatch: extra={actual-listed} missing={listed-actual}'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as td:
    tdp = Path(td)
    roles = {}
    for role in ('root', 'timestamp', 'snapshot', 'targets'):
        raw = (root / f'tuf/{role}.json').read_text(encoding='utf-8')
        obj = json.loads(raw)
        m = re.search(r'"signed"\s*:\s*(\{.*\})\s*\}\s*$', raw, re.S)
        assert obj['signed']['_type'] == role and m
        roles[role] = (obj, m.group(1).encode('utf-8'))
    ro = roles['root'][0]
    for role in ('root', 'timestamp', 'snapshot', 'targets'):
        obj, sbytes = roles[role]
        se = obj['signatures'][0]
        assert se['keyid'] in ro['signed']['roles'][role]['keyids']
        pk_hex = ro['signed']['keys'][se['keyid']]['keyval']['public']
        der = bytes.fromhex('302a300506032b6570032100') + bytes.fromhex(pk_hex)
        (tdp / 'k.pem').write_text('-----BEGIN PUBLIC KEY-----\n' + base64.b64encode(der).decode() + '\n-----END PUBLIC KEY-----\n')
        (tdp / 's.bin').write_bytes(bytes.fromhex(se['sig'])); (tdp / 'm.bin').write_bytes(sbytes)
        subprocess.run(['openssl', 'pkeyutl', '-verify', '-pubin', '-inkey', str(tdp/'k.pem'), '-rawin', '-in', str(tdp/'m.bin'), '-sigfile', str(tdp/'s.bin')], check=True, stdout=subprocess.DEVNULL)
assert roles['timestamp'][0]['signed']['meta']['snapshot.json']['hashes']['sha256'] == sha(root / 'tuf/snapshot.json')
assert roles['snapshot'][0]['signed']['meta']['targets.json']['hashes']['sha256'] == sha(root / 'tuf/targets.json')
tgts = roles['targets'][0]['signed']['targets']
assert tgts['bin/vura-6.0.0-darwin-arm64']['hashes']['sha256'] == sha(root / 'bin/vura-6.0.0-darwin-arm64')
assert tgts['specs/VuraV6CamelKernel.lean']['hashes']['sha256'] == sha(root / 'specs/VuraV6CamelKernel.lean')
spdx, cdx = json.loads((root/'sbom/sbom.spdx.json').read_text()), json.loads((root/'sbom/sbom.cdx.json').read_text())
assert spdx['spdxVersion'] == 'SPDX-2.3' and cdx['bomFormat'] == 'CycloneDX' and len(spdx['packages']) == len(cdx['components']) >= 10
copyleft = re.compile(r'\b(?:GPL|AGPL|LGPL|SSPL|EUPL)\b', re.I)
for pkg in spdx['packages']: assert not copyleft.search(pkg['licenseConcluded'])
lean = (root / 'specs/VuraV6CamelKernel.lean').read_text(encoding='utf-8')
assert lean.startswith('-- SPDX-License-Identifier: Apache-2.0') and 'theorem vura_v6_camel_kernel_sound' in lean
forb = [x.encode() for x in ['LicenseRef-'+'Zenkit-Proprietary', 'BEGIN '+'PRIVATE KEY', 'zenkit-'+'labs/', '/'+'Users/', '/'+'home/', '__'+'DWARF', 'DW_AT_'+'comp_dir']]
stale = ('vuro'+'mat').encode()
for rel in sorted(actual):
    assert not rel.endswith(('.rs', '.rsn', '.vuro', '.c', '.pem', '.key')), f'source/key leaked: {rel}'
    if rel.endswith('.sig'): continue
    raw = (root / rel).read_bytes()
    for m in forb: assert m not in raw, f'forbidden marker in {rel}'
    assert stale not in raw.lower(), f'stale brand in {rel}'
    if rel.startswith('bin/'): assert len(raw) <= 3145728
print(f'[verify] 4/5 Verified {len(actual)} files, 4-role OpenSSL TUF v1, {len(spdx["packages"])} SBOM pkgs, <=3.0MB vura binary & Lean 4 CaMeL kernel.')
print('[verify] 5/5 PASS: SHA256SUMS + Ed25519 + 4-Role TUF + SBOM + Zero-Leak + Zero-DWARF verified.')
PYEOF
