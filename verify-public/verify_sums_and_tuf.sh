#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
# 1-Command Public Release Verifier for weiyangzen/vura (Vura v5.0).
set -euo pipefail
BUNDLE_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
while [[ $# -gt 0 ]]; do
  case "$1" in --bundle-dir) BUNDLE_DIR="$2"; shift 2 ;; -h|--help) echo "Usage: $0 [--bundle-dir DIR]"; exit 0 ;; *) exit 2 ;; esac
done
cd "$BUNDLE_DIR"
echo "[verify] 1/5 Verifying SHA256SUMS..."
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
echo "[verify] 2/5 Verifying Ed25519 SHA256SUMS.sig & signed binary .sig via OpenSSL..."
openssl pkeyutl -verify -pubin -inkey vura-release-ed25519.pub -rawin -in SHA256SUMS -sigfile SHA256SUMS.sig
BIN_FOUND=0
for b in bin/vura-*; do
  [[ "$b" == *.sig || ! -f "$b" ]] && continue
  BIN_FOUND=1
  openssl pkeyutl -verify -pubin -inkey vura-release-ed25519.pub -rawin -in "$b" -sigfile "${b}.sig"
done
[[ "$BIN_FOUND" -eq 1 ]] || { echo "ERROR: no signed vura binary under bin/" >&2; exit 1; }
echo "[verify] 3/5 Verifying 4-role TUF chain, SBOMs, WIT @0.3.0, Lean 4 V5 spec & zero-leak/zero-DWARF..."
python3 - "$BUNDLE_DIR" <<'PYEOF'
import hashlib, json, re, sys
from pathlib import Path
root = Path(sys.argv[1])
listed = {line.split("  ", 1)[1] for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()}
repo_meta = {"SHA256SUMS", "SHA256SUMS.sig", "LICENSE", "NO-CLAUDE.md", "AGENTS.md", "CLAUDE.md", "SECURITY.md", "robots.txt", ".gitignore", ".claudeignore"}
repo_prefixes = (".git/", ".github/", ".claude/", ".well-known/")
actual = set()
for p in sorted(root.rglob("*")):
    rel = p.relative_to(root).as_posix()
    if rel in (".git", ".github", ".claude", ".well-known") or rel.startswith(repo_prefixes): continue
    assert not p.is_symlink(), f"forbidden symlink: {p}"
    if p.is_file() and rel not in repo_meta: actual.add(rel)
assert actual == listed, f"SHA256SUMS mismatch: extra={actual-listed} missing={listed-actual}"
tuf = {k: json.loads((root / f"tuf/{k}.json").read_text(encoding="utf-8")) for k in ("root", "timestamp", "snapshot", "targets")}
for k, ms in [("root", 2), ("timestamp", 1), ("snapshot", 1), ("targets", 1)]:
    assert tuf[k]["signed"]["_type"] == k and len(tuf[k]["signatures"]) >= ms
canon = lambda o: json.dumps(o, sort_keys=True, separators=(",", ":")).encode()
assert tuf["timestamp"]["signed"]["meta"]["snapshot.json"]["hashes"]["sha256"] == hashlib.sha256(canon(tuf["snapshot"]["signed"])).hexdigest()
assert tuf["snapshot"]["signed"]["meta"]["targets.json"]["hashes"]["sha256"] == hashlib.sha256(canon(tuf["targets"]["signed"])).hexdigest()
spdx, cdx = json.loads((root / "sbom/sbom.spdx.json").read_text()), json.loads((root / "sbom/sbom.cdx.json").read_text())
assert spdx["spdxVersion"] == "SPDX-2.3" and cdx["bomFormat"] == "CycloneDX" and len(spdx["packages"]) == len(cdx["components"]) >= 10
copyleft_re = re.compile(r"(?<![A-Za-z0-9-])(?:GPL|AGPL|LGPL|SSPL|EUPL)(?![A-Za-z0-9-])", re.I)
for pkg in spdx["packages"]: assert not copyleft_re.search(pkg["licenseConcluded"])
assert hashlib.sha256((root / "specs/v0_3/HitlSignedReceipt.wit").read_bytes()).hexdigest() == "61b4f4d5e209b29bf249125c1d102a93c7142761a78016845a3b3a5ed4d748e9"
lean_txt = (root / "specs/BrowserUltimateSpec.lean").read_text(encoding="utf-8")
assert "Apache-2.0" in lean_txt.splitlines()[0] and "def VuraV5SafetyInvariant" in lean_txt
forbidden = [x.encode() for x in ["LicenseRef-" + "Zenkit-Proprietary", "BEGIN " + "PRIVATE KEY", "zenkit-" + "labs/vura", "zenkit-" + "labs/zenmail", "/" + "Users/", "/" + "home/", "__" + "DWARF", "DW_AT_" + "comp_dir"]]
stale = ("vuro" + "mat").encode()
for rel in sorted(actual):
    assert not rel.endswith(".rs"), f"Rust source leaked: {rel}"
    if rel.endswith(".sig"): continue
    raw = (root / rel).read_bytes()
    for m in forbidden: assert m not in raw, f"forbidden marker in {rel}"
    assert stale not in raw.lower(), f"stale brand in {rel}"
    if rel.startswith("bin/"): assert len(raw) <= 5_033_165
print(f"[verify] 4/5 Verified {len(actual)} files, TUF v{tuf['targets']['signed']['version']}, {len(spdx['packages'])} SBOM packages, signed vura binary, WIT @0.3.0 & Lean 4 V5 spec.")
print("[verify] 5/5 PASS: SHA256SUMS + Ed25519 + TUF + SBOM + Zero-Leak + Zero-DWARF verified.")
PYEOF
