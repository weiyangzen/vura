<!-- SPDX-License-Identifier: Apache-2.0 OR CC0-1.0 -->
# Vura v6.0.0 Security Policy & Cryptographic Verification

- **W^X Invariant**: `allow-jit=false` on Plane A (`Vura.app`) and Plane C (`vura`), `0` RWX pages, 16-byte `JSValue`.
- **CaMeL Formal Kernel**: Verified in Lean 4 (`specs/VuraV6CamelKernel.lean`, `0 sorry`, `[propext, Quot.sound]`).
- **Supply Chain**: 4-role TUF v1.0.31 + RFC 8032 Ed25519 + zero-copyleft SPDX-2.3 & CycloneDX-1.5 SBOMs.
- **Zero-Phone-Home**: Verified rootlessly via `verify-public/zero_phone_home_check.sh`.
