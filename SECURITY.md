# Security Policy (`Vura`)

## Reporting a Vulnerability

**Do not open a public GitHub issue for security vulnerabilities.**

Please report suspected vulnerabilities privately via GitHub Private Vulnerability
Reporting on `weiyangzen/vura` (Security tab -> *Report a vulnerability*) or via
`security@zenkitlabs.com` with:
- Affected Vura release version, OS, and architecture
- Minimal reproduction steps or proof-of-concept
- Expected vs. actual isolation boundary behavior (Plane A `Vura.app`, Plane C `vura`, Plane B `CompatPane`, IFC Broker, HITL, or MailDeck reader)

## Response & Patch SLAs

| Severity | Initial Acknowledgement | Target Patch / Advisory SLA |
|---|---|---|
| Critical / Active Chromium-CEF 0-day / Sandbox Escape / HITL Bypass | <= 12 hours | **<= 48 hours** (delta TUF update) |
| High (Cross-Plane CometJacking / Egress Firewall Bypass) | <= 24 hours | <= 5 business days |
| Medium / Low | <= 72 hours | Next scheduled biweekly release |

## Security Architecture Summary

1. **Arch 4S Dual-Plane Zero-JIT W^X**: Both Plane A (`Vura.app`) and Plane C (`vura`) enforce `allow-jit=false` / `ACG=true`, zero RWX memory mappings, and safe 16-byte `JSValue` representation.
2. **Rule-of-2 Multi-Process Isolation**: Zero untrusted HTML/DOM/media/MIME parsing runs inside the privileged Browser Kernel process.
3. **Plane B Quarantine (`CompatPane`)**: Legacy stock Chromium/CEF processes execute inside OS sandboxes (`Seatbelt` / `seccomp-bpf + Landlock` / `AppContainer`) with zero access to OS-Keychain secrets or MailDeck tokens, and cold-unload to `0 B` RSS when idle.
4. **CaMeL Dual-LLM & Formal Lean 4 IFC Broker**: Untrusted content is separated from tool-capable Planner LLMs; the deterministic broker enforces non-exfiltration across `Untrusted -> SanitizedSchema -> DraftProposal -> HitlSignedWrite` (formally proved in Lean 4 in `specs/BrowserUltimateSpec.lean`) plus a per-turn URL/egress taint firewall.
5. **Hardware-Signed HITL & TUF Distribution**: Sensitive external side effects require a single-use cryptographic `HitlSignedReceipt` (`payload_sha256` + hardware signature). All official releases are code-signed, Ed25519-signed, and anchored by 4-role TUF transparency metadata published alongside `SHA256SUMS`.
