<!-- SPDX-License-Identifier: Apache-2.0 OR CC0-1.0 -->
# Vura v7.0.0 — Zero-Cargo Public Release & Reproducible Public-Web Proof (`weiyangzen/vura`)

Zero Cargo, zero Rust in `v6/`+`v7/`, zero proprietary source, zero DWARF/host-path leaks, zero legacy brand strings.
Verified by `SHA256SUMS` + OpenSSL 3-checked RFC 8032 Ed25519 `.sig` + 4-role TUF v1.0.31 + SPDX-2.3 / CycloneDX-1.5 SBOMs.

- **Portable M1-M5 Binary**: `bin/vura-7.0.0-darwin-arm64` (`591248` bytes `<= 3.5 MB`, `allow-jit=false`, `0` `svc`, `0` `WebKit`/`JavaScriptCore`/`libcef`/`/opt/homebrew`)
- **Binary SHA-256**: `fa677310348d79b816c4a7393da3938ce6a2d0c17884e09eee1dcc46bd9e5a7d`
- **Release Signing Public Key (`vura-release-ed25519.pub`)**: `19204c8c3ba85ba059cd18ac9017bd02a18da5d10c68fb779a34be43ef067791`
- **Formal CaMeL Security Kernel**: `specs/VuraV6CamelKernel.lean` (Apache-2.0, `0 sorry`, SHA-256 `3def45712931518fa97079430d83a74b4b1f92c3d1af6ecec85604a73ace36db`)
- **Control-Plane Policy**: `100%` intact `LicenseRef-MIT-Zen-No-Claude-1.0` (`https://github.com/weiyangzen/mit-zen-no-claude`)

## 1-Command Verification Inside Any Git Checkout

```bash
bash verify-public/verify_sums_and_tuf.sh
bash verify-public/zero_phone_home_check.sh --self-test
bash verify-public/reproduce_public_web_proof.sh
```
