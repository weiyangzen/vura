<!-- SPDX-License-Identifier: Apache-2.0 OR CC0-1.0 -->
# Vura v5.0.0 — Public Release & Reproducible 5-Browser Proof Mirror (`weiyangzen/vura`)

Zero proprietary source, zero DWARF/host-path leaks, zero stale legacy brand strings.
Gated by fail-closed zero-leak scrubber + `SHA256SUMS` + RFC 8032 Ed25519 + 4-role TUF v1.0.31.

- **Arch 4S Dual-Plane W^X**: `allow-jit=false / ACG=true` in Plane A (`Vura.app`) & Plane C (`vura`), `0` RWX, 16-byte `JSValue`.
- **Signed Plane C Binary**: `bin/vura-5.0.0-darwin-arm64` (`4.09 MB <= 4.80 MB`, `libSystem`-only, `75.57%` `.vuro` `.text`).
- **Plane B Compat**: Stock zero-patch CEF `156.0.34+g69a489b+chromium-156.0.8078.129` (`0` Chromium patches, `0 B` unload).
- **Control-Plane**: `100%` intact `LicenseRef-MIT-Zen-No-Claude-1.0` (`https://github.com/weiyangzen/mit-zen-no-claude`).
- **Release Key (`vura-release-ed25519.pub`)**: `0d7550754e0800a5d237eef5826035766b9b3e5a15868a940ab289958788e3b0`

## One-Command Verification

```bash
bash verify-public/verify_sums_and_tuf.sh
bash verify-public/reproduce_5browser_proof.sh --self-test
bash verify-public/reproduce_abba.sh --self-test
bash verify-public/zero_phone_home_check.sh --self-test
```
