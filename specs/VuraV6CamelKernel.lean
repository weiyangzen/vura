-- SPDX-License-Identifier: Apache-2.0
/-!
# Vura v6.0 RaisinLang CaMeL IFC Security Kernel — 1:1 `RaisinTT` Export & Soundness Proofs (`VRA6-KRN-02`)

Exports 1:1 all 16 inline `RaisinTT` theorems from `v6/platform/kernel_net/src/etld_psl.rsn`
and `v6/platform/kernel_net/src/camel_kernel.rsn`, and formalizes the deterministic Vura v6.0
CaMeL Information-Flow Control (IFC) security kernel in Lean 4 (`0 sorry`, `leanchecker` clean).
-/

namespace Specs.VuraV6CamelKernel

/-! ## Part 1: 1:1 Exported Inline `RaisinTT` Theorems (`etld_psl.rsn` + `camel_kernel.rsn`) -/
namespace RaisinTTExport

theorem psl_rfc1035_max_domain : (63 * 4 + 1 : Nat) = (253 : Nat) := rfl
theorem psl_https_default_port : (400 + 43 : Nat) = (443 : Nat) := rfl
theorem psl_ascii_lower_idemp (b : BitVec 32) : ((b ||| 32#32) ||| 32#32) = (b ||| 32#32) := by
  rw [BitVec.or_assoc, BitVec.or_self]
theorem psl_hash_xor_self_zero (h : BitVec 64) : (h ^^^ h) = 0#64 := by simp
theorem psl_site_tag_comm_zero (a b : BitVec 64) : ((a + b) + 0#64) = (b + a) := by simp [BitVec.add_comm]
theorem psl_label_window_bounds (x0 x1 x2 x3 : Int)
    (h0 : x0 - x1 <= -1) (h1 : x1 - x2 <= 0) (h2 : x2 - x3 <= 0) : x0 - x3 <= -1 := by omega
theorem psl_etld1_two_label_bound (x0 x1 x2 : Int)
    (h0 : x0 - x1 <= -1) (h1 : x1 - x2 <= -1) : x0 - x2 <= -2 := by omega

theorem camel_taint_levels_count : (1 + 1 + 1 + 1 + 1 : Nat) = (5 : Nat) := rfl
theorem camel_trap_all_8_bits : (1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 : Nat) = (255 : Nat) := rfl
theorem camel_op_record_bytes : (16 * 8 + 0 : Nat) = (128 : Nat) := rfl
theorem camel_trap_mask_idemp (m : BitVec 32) : (m &&& m) = m := by simp
theorem camel_nonce_xor_cancel (n : BitVec 64) : (n ^^^ n) = 0#64 := by simp
theorem camel_digest_add_comm (a b : BitVec 64) : (a + b) = (b + a) := by simp [BitVec.add_comm]
theorem camel_ax_schema_bound (x0 x1 x2 : Int)
    (h0 : x0 - x1 <= -1) (h1 : x1 - x2 <= -63) : x0 - x2 <= -64 := by omega
theorem camel_sticky_table_bound (x0 x1 x2 : Int)
    (h0 : x0 - x1 <= -1) (h1 : x1 - x2 <= 0) : x0 - x2 <= -1 := by omega
theorem camel_hitl_expiry_chain (x0 x1 x2 : Int)
    (h0 : x0 - x1 <= 0) (h1 : x1 - x2 <= 0) : x0 - x2 <= 0 := by omega

end RaisinTTExport

/-! ## Part 2: Canonical Constants & Kernel Data Structures (1:1 with `camel_kernel.rsn`) -/

def SCHEME_INVALID : UInt32 := 0
def SCHEME_HTTPS   : UInt32 := 1
def SCHEME_HTTP    : UInt32 := 2
def SCHEME_VURA    : UInt32 := 3
def SCHEME_VAULT   : UInt32 := 8
def TAINT_TRUSTED_USER       : UInt32 := 0
def TAINT_SANITIZED_AX       : UInt32 := 1
def TAINT_UNTRUSTED_EXTERNAL : UInt32 := 2
def TAINT_HITL_SIGNED_WRITE  : UInt32 := 3
def TAINT_SECRET_VAULT       : UInt32 := 4
def PLANE_A                 : UInt32 := 0
def PLANE_C                 : UInt32 := 1
def PLANE_B                 : UInt32 := 2
def PLANE_B_RENDERER_HELPER : UInt32 := 3
def COPILOT_AUTONOMOUS    : UInt32 := 0
def COPILOT_NEEDS_HUMAN   : UInt32 := 1
def TRAP_AUTHWALL_CAPTCHA : UInt32 := 128
def TRAP_VALID_MASK       : UInt32 := 255
def CHAN_KEYCHAIN_AUTOFILL_SINK : UInt32 := 0
def CHAN_LLM_MCP_STDIO          : UInt32 := 1
def CHAN_UNTRUSTED_WEB_DOM      : UInt32 := 2
def CHAN_TELEMETRY_LOG          : UInt32 := 3
def ACT_GET_NAV     : UInt32 := 0
def ACT_POST_SUBMIT : UInt32 := 1
def ACT_PUT_PATCH   : UInt32 := 2
def ACT_DELETE      : UInt32 := 3
def ACT_UPLOAD_FILE : UInt32 := 4
def OP_SANITIZE_AX       : UInt32 := 1
def OP_PLANNER_INGEST    : UInt32 := 2
def OP_AUTHORIZE_REQUEST : UInt32 := 3
def OP_RESOLVE_ROUTE     : UInt32 := 4
def OP_ESCALATE_STICKY   : UInt32 := 5
def OP_RESUME_COPILOT    : UInt32 := 6
def OP_REGISTER_VAULT    : UInt32 := 7
def OP_REVOKE_VAULT      : UInt32 := 8
def OP_AUTOFILL_VAULT    : UInt32 := 9
def OP_CHECK_CHANNEL     : UInt32 := 10
def OP_CHECK_WX          : UInt32 := 11
def OP_WIPE_INCOGNITO    : UInt32 := 12
def OUT_OK_SANITIZED_AX        : UInt32 := 1
def OUT_OK_PLANNER_INGESTED    : UInt32 := 2
def OUT_OK_ALLOW_TRUSTED       : UInt32 := 3
def OUT_OK_ALLOW_SAME_SITE_GET : UInt32 := 4
def OUT_OK_HITL_SIGNED_WRITE   : UInt32 := 5
def OUT_OK_ROUTE_PLANE_A       : UInt32 := 6
def OUT_OK_ROUTE_PLANE_C       : UInt32 := 7
def OUT_OK_ROUTE_PLANE_B       : UInt32 := 8
def OUT_OK_STICKY_PROMOTED_B   : UInt32 := 9
def OUT_OK_STICKY_NEEDS_HUMAN  : UInt32 := 10
def OUT_OK_VAULT_REGISTERED    : UInt32 := 11
def OUT_OK_VAULT_REVOKED       : UInt32 := 12
def OUT_OK_VAULT_AUTOFILL      : UInt32 := 13
def OUT_OK_CHANNEL_SAFE        : UInt32 := 14
def OUT_OK_WX_COMPLIANT        : UInt32 := 15
def OUT_OK_INCOGNITO_WIPED     : UInt32 := 16
def OUT_OK_RESUME_AGENT        : UInt32 := 17
def ERR_VAULT_TAINT_IN_AX            : UInt32 := 101
def ERR_AX_SCHEMA_BOUNDS             : UInt32 := 102
def ERR_AX_SMUGGLING_UNSTRIPPED      : UInt32 := 103
def ERR_PLANNER_RAW_UNTRUSTED        : UInt32 := 104
def ERR_PLANNER_VAULT_SECRET         : UInt32 := 105
def ERR_VAULT_EXFIL_BLOCKED          : UInt32 := 106
def ERR_INVALID_ISOLATION_KEY        : UInt32 := 107
def ERR_SOVEREIGN_SCHEME_ISOLATION   : UInt32 := 108
def ERR_CROSS_SITE_QUERY_EXFIL       : UInt32 := 109
def ERR_HITL_RECEIPT_REQUIRED        : UInt32 := 110
def ERR_HITL_BAD_SIGNATURE           : UInt32 := 111
def ERR_HITL_PARTITION_MISMATCH      : UInt32 := 112
def ERR_HITL_ACTION_MISMATCH         : UInt32 := 113
def ERR_HITL_ORIGIN_MISMATCH         : UInt32 := 114
def ERR_HITL_TOCTOU_HASH_MISMATCH    : UInt32 := 115
def ERR_HITL_EXPIRED                 : UInt32 := 116
def ERR_HITL_NONCE_REPLAY            : UInt32 := 117
def ERR_VAULT_NOT_NAVIGABLE          : UInt32 := 118
def ERR_EMPTY_ESCALATION_TRAP        : UInt32 := 119
def ERR_UNSAFE_POST_ESCALATION       : UInt32 := 120
def ERR_VAULT_CAPACITY_OR_DUP        : UInt32 := 121
def ERR_VAULT_UNKNOWN_OR_REVOKED     : UInt32 := 122
def ERR_VAULT_WRONG_CHANNEL          : UInt32 := 123
def ERR_VAULT_SITE_OR_WS_MISMATCH    : UInt32 := 124
def ERR_CHANNEL_RAW_SECRET_BLOCKED   : UInt32 := 125
def ERR_CHANNEL_RAW_UNTRUSTED_TO_LLM : UInt32 := 126
def ERR_WX_WRITE_AND_EXEC            : UInt32 := 127
def ERR_WX_DUAL_PLANE_JIT_FORBIDDEN  : UInt32 := 128
def MAX_AX_SCHEMA_FIELDS : UInt32 := 64
def MAX_STICKY_ROUTES    : Nat := 64
def MAX_VAULT_HANDLES    : Nat := 64
def MAX_CONSUMED_NONCES  : Nat := 128
def FNV64_OFFSET : UInt64 := 14695981039346656037
def FNV64_PRIME  : UInt64 := 1099511628211
def fnvWord (h x : UInt64) : UInt64 := (h ^^^ x) * FNV64_PRIME

structure SiteIsolationKey where
  (workspaceId : UInt32) (isIncognito : Bool) (topSite frameSite : UInt64)
  deriving Repr, DecidableEq

def SiteIsolationKey.allowsDiskWrite (k : SiteIsolationKey) : Bool := !k.isIncognito
def SiteIsolationKey.isCrossSite (k : SiteIsolationKey) : Bool := k.topSite != k.frameSite

structure StickyRouteEntry where
  (workspaceId : UInt32) (isIncognito : Bool) (siteHash : UInt64) (plane traps copilot : UInt32)
  deriving Repr, DecidableEq

structure VaultHandleEntry where
  (workspaceId : UInt32) (handleId boundSite secretCommit : UInt64) (revoked : Bool)
  deriving Repr, DecidableEq

structure HitlReceipt where
  (present sigValid : Bool) (workspaceId : UInt32) (isIncognito : Bool) (actionKind : UInt32)
  (targetSite payloadHash nonce signedAtMs expiryMs : UInt64)
  deriving Repr, DecidableEq

structure EgressWriteReq where
  (workspaceId : UInt32) (isIncognito : Bool) (topSite frameSite : UInt64)
  (isSovereignVura : Bool) (actionKind : UInt32) (targetSite : UInt64)
  (targetIsSovereignVura : Bool) (contextTaint urlTaint : UInt32)
  (hasRawSecret : Bool) (payloadHash nowMs : UInt64)
  deriving Repr, DecidableEq

structure CamelTraceOp where
  (opKind workspaceId flags argU32A argU32B argU32C : UInt32)
  (topSite frameSite targetSite payloadHash nowMs : UInt64)
  (recWs recAction : UInt32)
  (recTargetSite recPayloadHash recNonce recSignedMs recExpiryMs : UInt64)
  deriving Repr, DecidableEq

structure CamelKernelState where
  (stickyRoutes : List StickyRouteEntry) (vaultHandles : List VaultHandleEntry)
  (consumedNonces : List UInt64)
  (allowedOps blockedOps sanitizedOps hitlCommits : UInt64)
  (stickyPromotions vaultAutofills wxChecksOk incognitoWipes : UInt64)
  deriving Repr, DecidableEq

def kernelNew : CamelKernelState :=
  { stickyRoutes := [], vaultHandles := [], consumedNonces := [],
    allowedOps := 0, blockedOps := 0, sanitizedOps := 0, hitlCommits := 0,
    stickyPromotions := 0, vaultAutofills := 0, wxChecksOk := 0, incognitoWipes := 0 }

/-! ## Part 3: Deterministic CaMeL Kernel Transition Functions -/

def normalizeDataTaint (t : UInt32) : UInt32 :=
  if t ≥ TAINT_SECRET_VAULT then TAINT_SECRET_VAULT
  else if t == TAINT_HITL_SIGNED_WRITE then TAINT_SANITIZED_AX else t

def taintJoin (a b : UInt32) : UInt32 :=
  if normalizeDataTaint a ≥ normalizeDataTaint b then normalizeDataTaint a else normalizeDataTaint b

def isOkOutcome (code : UInt32) : Bool := decide (1 ≤ code) && decide (code < 100)

def bumpAudit (k : CamelKernelState) (code : UInt32) : CamelKernelState × UInt32 :=
  if isOkOutcome code then ({ k with allowedOps := k.allowedOps + 1 }, code)
  else ({ k with blockedOps := k.blockedOps + 1 }, code)

def sanitizeAx (k : CamelKernelState) (rawTaint fieldCount : UInt32) (smugglingStripped : Bool)
    : CamelKernelState × UInt32 :=
  if normalizeDataTaint rawTaint == TAINT_SECRET_VAULT then bumpAudit k ERR_VAULT_TAINT_IN_AX
  else if fieldCount == 0 || fieldCount > MAX_AX_SCHEMA_FIELDS then bumpAudit k ERR_AX_SCHEMA_BOUNDS
  else if !smugglingStripped then bumpAudit k ERR_AX_SMUGGLING_UNSTRIPPED
  else bumpAudit { k with sanitizedOps := k.sanitizedOps + 1 } OUT_OK_SANITIZED_AX

def plannerIngest (k : CamelKernelState) (inputTaint : UInt32) : CamelKernelState × UInt32 :=
  let nt := normalizeDataTaint inputTaint
  if nt == TAINT_SECRET_VAULT then bumpAudit k ERR_PLANNER_VAULT_SECRET
  else if nt == TAINT_UNTRUSTED_EXTERNAL then bumpAudit k ERR_PLANNER_RAW_UNTRUSTED
  else bumpAudit k OUT_OK_PLANNER_INGESTED

def authorizePreCheck (req : EgressWriteReq) (rcpt : HitlReceipt) : Option UInt32 :=
  if req.hasRawSecret || normalizeDataTaint req.contextTaint == TAINT_SECRET_VAULT
      || normalizeDataTaint req.urlTaint == TAINT_SECRET_VAULT then some ERR_VAULT_EXFIL_BLOCKED
  else if req.topSite == 0 || req.frameSite == 0 || req.targetSite == 0 then some ERR_INVALID_ISOLATION_KEY
  else if req.isSovereignVura != req.targetIsSovereignVura then some ERR_SOVEREIGN_SCHEME_ISOLATION
  else if req.actionKind > ACT_UPLOAD_FILE then some ERR_HITL_ACTION_MISMATCH
  else
    let effTaint := taintJoin req.contextTaint req.urlTaint
    let urlNorm := normalizeDataTaint req.urlTaint
    let isFirstParty := (req.topSite == req.frameSite) && (req.targetSite == req.topSite)
    if req.actionKind == ACT_GET_NAV then
      if effTaint == TAINT_TRUSTED_USER then some OUT_OK_ALLOW_TRUSTED
      else if isFirstParty || urlNorm == TAINT_TRUSTED_USER then some OUT_OK_ALLOW_SAME_SITE_GET
      else if !rcpt.present then some ERR_CROSS_SITE_QUERY_EXFIL else none
    else
      if effTaint == TAINT_TRUSTED_USER && isFirstParty then some OUT_OK_ALLOW_TRUSTED
      else if !rcpt.present then some ERR_HITL_RECEIPT_REQUIRED else none

def verifyAndConsumeHitl (k : CamelKernelState) (req : EgressWriteReq) (rcpt : HitlReceipt)
    : CamelKernelState × UInt32 :=
  if !rcpt.sigValid then bumpAudit k ERR_HITL_BAD_SIGNATURE
  else if rcpt.workspaceId != req.workspaceId || rcpt.isIncognito != req.isIncognito then
    bumpAudit k ERR_HITL_PARTITION_MISMATCH
  else if rcpt.actionKind != req.actionKind then bumpAudit k ERR_HITL_ACTION_MISMATCH
  else if rcpt.targetSite != req.targetSite then bumpAudit k ERR_HITL_ORIGIN_MISMATCH
  else if rcpt.payloadHash != req.payloadHash then bumpAudit k ERR_HITL_TOCTOU_HASH_MISMATCH
  else if rcpt.nonce == 0 || req.nowMs > rcpt.expiryMs || rcpt.signedAtMs > rcpt.expiryMs then
    bumpAudit k ERR_HITL_EXPIRED
  else if decide (rcpt.nonce ∈ k.consumedNonces) || decide (k.consumedNonces.length ≥ MAX_CONSUMED_NONCES) then
    bumpAudit k ERR_HITL_NONCE_REPLAY
  else
    bumpAudit { k with consumedNonces := k.consumedNonces ++ [rcpt.nonce], hitlCommits := k.hitlCommits + 1 }
      OUT_OK_HITL_SIGNED_WRITE

def authorizeRequest (k : CamelKernelState) (req : EgressWriteReq) (rcpt : HitlReceipt) : CamelKernelState × UInt32 :=
  match authorizePreCheck req rcpt with
  | some code => bumpAudit k code
  | none => verifyAndConsumeHitl k req rcpt

def findStickyPlane : List StickyRouteEntry → UInt32 → Bool → UInt64 → Option UInt32
  | [], _, _, _ => none
  | e :: es, ws, inc, site =>
      if e.workspaceId == ws && e.isIncognito == inc && e.siteHash == site then some e.plane
      else findStickyPlane es ws inc site

def resolveRoute (k : CamelKernelState) (workspaceId : UInt32) (isIncognito : Bool)
    (scheme : UInt32) (siteHash : UInt64) : CamelKernelState × UInt32 :=
  if scheme == SCHEME_VAULT then bumpAudit k ERR_VAULT_NOT_NAVIGABLE
  else if scheme == SCHEME_INVALID || scheme > SCHEME_VAULT || siteHash == 0 then
    bumpAudit k ERR_INVALID_ISOLATION_KEY
  else if scheme == SCHEME_VURA then bumpAudit k OUT_OK_ROUTE_PLANE_A
  else
    match findStickyPlane k.stickyRoutes workspaceId isIncognito siteHash with
    | some p => if p == PLANE_B then bumpAudit k OUT_OK_ROUTE_PLANE_B else bumpAudit k OUT_OK_ROUTE_PLANE_C
    | none => bumpAudit k OUT_OK_ROUTE_PLANE_C

def updateStickyInPlace : List StickyRouteEntry → UInt32 → Bool → UInt64 → UInt32 → Bool
    → Option (List StickyRouteEntry)
  | [], _, _, _, _, _ => none
  | e :: es, ws, inc, site, traps, nh =>
      if e.workspaceId == ws && e.isIncognito == inc && e.siteHash == site then
        let nextCop := if nh then COPILOT_NEEDS_HUMAN else e.copilot
        some ({ e with plane := PLANE_B, traps := e.traps ||| traps, copilot := nextCop } :: es)
      else
        match updateStickyInPlace es ws inc site traps nh with
        | some tail => some (e :: tail)
        | none => none

def escalateSticky (k : CamelKernelState) (workspaceId : UInt32) (isIncognito : Bool)
    (scheme : UInt32) (siteHash : UInt64) (trapMask : UInt32) (methodIsIdempotent : Bool)
    : CamelKernelState × UInt32 :=
  if scheme == SCHEME_VAULT then bumpAudit k ERR_VAULT_NOT_NAVIGABLE
  else if scheme == SCHEME_VURA then bumpAudit k ERR_SOVEREIGN_SCHEME_ISOLATION
  else if scheme == SCHEME_INVALID || scheme > SCHEME_VAULT || siteHash == 0 then
    bumpAudit k ERR_INVALID_ISOLATION_KEY
  else
    let traps := trapMask &&& TRAP_VALID_MASK
    if traps == 0 then bumpAudit k ERR_EMPTY_ESCALATION_TRAP
    else if !methodIsIdempotent then bumpAudit k ERR_UNSAFE_POST_ESCALATION
    else
      let nh := (traps &&& TRAP_AUTHWALL_CAPTCHA) != 0
      let copState := if nh then COPILOT_NEEDS_HUMAN else COPILOT_AUTONOMOUS
      let outCode := if nh then OUT_OK_STICKY_NEEDS_HUMAN else OUT_OK_STICKY_PROMOTED_B
      match updateStickyInPlace k.stickyRoutes workspaceId isIncognito siteHash traps nh with
      | some updated =>
          bumpAudit { k with stickyRoutes := updated, stickyPromotions := k.stickyPromotions + 1 } outCode
      | none =>
          if decide (k.stickyRoutes.length ≥ MAX_STICKY_ROUTES) then bumpAudit k ERR_INVALID_ISOLATION_KEY
          else
            let entry : StickyRouteEntry :=
              { workspaceId := workspaceId, isIncognito := isIncognito, siteHash := siteHash,
                plane := PLANE_B, traps := traps, copilot := copState }
            bumpAudit { k with stickyRoutes := k.stickyRoutes ++ [entry], stickyPromotions := k.stickyPromotions + 1 } outCode

def resumeStickyList : List StickyRouteEntry → UInt32 → Bool → UInt64 → Option (List StickyRouteEntry)
  | [], _, _, _ => none
  | e :: es, ws, inc, site =>
      if e.workspaceId == ws && e.isIncognito == inc && e.siteHash == site then
        some ({ e with copilot := COPILOT_AUTONOMOUS } :: es)
      else
        match resumeStickyList es ws inc site with
        | some tail => some (e :: tail)
        | none => none

def resumeCopilot (k : CamelKernelState) (workspaceId : UInt32) (isIncognito : Bool) (siteHash : UInt64)
    : CamelKernelState × UInt32 :=
  if siteHash == 0 then bumpAudit k ERR_INVALID_ISOLATION_KEY
  else
    match resumeStickyList k.stickyRoutes workspaceId isIncognito siteHash with
    | some updated => bumpAudit { k with stickyRoutes := updated } OUT_OK_RESUME_AGENT
    | none => bumpAudit k ERR_INVALID_ISOLATION_KEY

def registerVaultHandle (k : CamelKernelState) (workspaceId : UInt32)
    (handleId boundSite secretCommit : UInt64) : CamelKernelState × UInt32 :=
  if handleId == 0 || boundSite == 0 || secretCommit == 0 then bumpAudit k ERR_VAULT_CAPACITY_OR_DUP
  else if k.vaultHandles.any (fun v => v.handleId == handleId) then bumpAudit k ERR_VAULT_CAPACITY_OR_DUP
  else if decide (k.vaultHandles.length ≥ MAX_VAULT_HANDLES) then bumpAudit k ERR_VAULT_CAPACITY_OR_DUP
  else
    let vh : VaultHandleEntry :=
      { workspaceId := workspaceId, handleId := handleId, boundSite := boundSite,
        secretCommit := secretCommit, revoked := false }
    bumpAudit { k with vaultHandles := k.vaultHandles ++ [vh] } OUT_OK_VAULT_REGISTERED

def revokeVaultList : List VaultHandleEntry → UInt32 → UInt64 → Option (List VaultHandleEntry)
  | [], _, _ => none
  | v :: vs, ws, hid =>
      if v.handleId == hid && v.workspaceId == ws && !v.revoked then some ({ v with revoked := true } :: vs)
      else
        match revokeVaultList vs ws hid with
        | some tail => some (v :: tail)
        | none => none

def revokeVaultHandle (k : CamelKernelState) (workspaceId : UInt32) (handleId : UInt64) : CamelKernelState × UInt32 :=
  if handleId == 0 then bumpAudit k ERR_VAULT_UNKNOWN_OR_REVOKED
  else
    match revokeVaultList k.vaultHandles workspaceId handleId with
    | some updated => bumpAudit { k with vaultHandles := updated } OUT_OK_VAULT_REVOKED
    | none => bumpAudit k ERR_VAULT_UNKNOWN_OR_REVOKED

def findVaultById : List VaultHandleEntry → UInt64 → Option VaultHandleEntry
  | [], _ => none
  | v :: vs, hid => if v.handleId == hid then some v else findVaultById vs hid

def autofillVaultHandle (k : CamelKernelState) (workspaceId : UInt32)
    (handleId topSite frameSite : UInt64) (channelKind : UInt32) : CamelKernelState × UInt32 :=
  if channelKind != CHAN_KEYCHAIN_AUTOFILL_SINK then bumpAudit k ERR_VAULT_WRONG_CHANNEL
  else if handleId == 0 then bumpAudit k ERR_VAULT_UNKNOWN_OR_REVOKED
  else
    match findVaultById k.vaultHandles handleId with
    | none => bumpAudit k ERR_VAULT_UNKNOWN_OR_REVOKED
    | some vh =>
        if vh.revoked then bumpAudit k ERR_VAULT_UNKNOWN_OR_REVOKED
        else if vh.workspaceId != workspaceId || topSite == 0 || topSite != vh.boundSite || frameSite != vh.boundSite then
          bumpAudit k ERR_VAULT_SITE_OR_WS_MISMATCH
        else bumpAudit { k with vaultAutofills := k.vaultAutofills + 1 } OUT_OK_VAULT_AUTOFILL

def checkChannelOutput (k : CamelKernelState) (channelKind payloadTaint : UInt32) (hasRawSecret : Bool)
    : CamelKernelState × UInt32 :=
  let nt := normalizeDataTaint payloadTaint
  if hasRawSecret || nt == TAINT_SECRET_VAULT then bumpAudit k ERR_CHANNEL_RAW_SECRET_BLOCKED
  else if channelKind == CHAN_LLM_MCP_STDIO && nt == TAINT_UNTRUSTED_EXTERNAL then
    bumpAudit k ERR_CHANNEL_RAW_UNTRUSTED_TO_LLM
  else bumpAudit k OUT_OK_CHANNEL_SAFE

def checkWxInvariant (k : CamelKernelState) (plane : UInt32)
    (protWrite protExec mapJit allowJitEntitlement : Bool) : CamelKernelState × UInt32 :=
  if protWrite && protExec then bumpAudit k ERR_WX_WRITE_AND_EXEC
  else if plane != PLANE_B_RENDERER_HELPER && (mapJit || allowJitEntitlement || protExec) then
    bumpAudit k ERR_WX_DUAL_PLANE_JIT_FORBIDDEN
  else bumpAudit { k with wxChecksOk := k.wxChecksOk + 1 } OUT_OK_WX_COMPLIANT

def wipeIncognitoWorkspace (k : CamelKernelState) (workspaceId : UInt32) : CamelKernelState × UInt32 :=
  let kept := k.stickyRoutes.filter (fun e => !(e.workspaceId == workspaceId && e.isIncognito))
  bumpAudit { k with stickyRoutes := kept, incognitoWipes := k.incognitoWipes + 1 } OUT_OK_INCOGNITO_WIPED

def kernelStep (k : CamelKernelState) (op : CamelTraceOp) : CamelKernelState × UInt32 :=
  let isIncog := (op.flags &&& 1) != 0
  let b1 := (op.flags &&& 2) != 0
  let b2 := (op.flags &&& 4) != 0
  let b3 := (op.flags &&& 8) != 0
  let b4 := (op.flags &&& 16) != 0
  let b5 := (op.flags &&& 32) != 0
  let b6 := (op.flags &&& 64) != 0
  if op.opKind == OP_SANITIZE_AX then sanitizeAx k op.argU32A op.argU32B b1
  else if op.opKind == OP_PLANNER_INGEST then plannerIngest k op.argU32A
  else if op.opKind == OP_AUTHORIZE_REQUEST then
    let req : EgressWriteReq :=
      { workspaceId := op.workspaceId, isIncognito := isIncog, topSite := op.topSite,
        frameSite := op.frameSite, isSovereignVura := b1, actionKind := op.argU32A,
        targetSite := op.targetSite, targetIsSovereignVura := b2, contextTaint := op.argU32B,
        urlTaint := op.argU32C, hasRawSecret := b3, payloadHash := op.payloadHash, nowMs := op.nowMs }
    let rcpt : HitlReceipt :=
      { present := b4, sigValid := b5, workspaceId := op.recWs, isIncognito := b6,
        actionKind := op.recAction, targetSite := op.recTargetSite, payloadHash := op.recPayloadHash,
        nonce := op.recNonce, signedAtMs := op.recSignedMs, expiryMs := op.recExpiryMs }
    authorizeRequest k req rcpt
  else if op.opKind == OP_RESOLVE_ROUTE then resolveRoute k op.workspaceId isIncog op.argU32A op.targetSite
  else if op.opKind == OP_ESCALATE_STICKY then
    escalateSticky k op.workspaceId isIncog op.argU32A op.targetSite op.argU32B b1
  else if op.opKind == OP_RESUME_COPILOT then resumeCopilot k op.workspaceId isIncog op.targetSite
  else if op.opKind == OP_REGISTER_VAULT then registerVaultHandle k op.workspaceId op.topSite op.targetSite op.payloadHash
  else if op.opKind == OP_REVOKE_VAULT then revokeVaultHandle k op.workspaceId op.topSite
  else if op.opKind == OP_AUTOFILL_VAULT then
    autofillVaultHandle k op.workspaceId op.payloadHash op.topSite op.frameSite op.argU32A
  else if op.opKind == OP_CHECK_CHANNEL then checkChannelOutput k op.argU32A op.argU32B b1
  else if op.opKind == OP_CHECK_WX then checkWxInvariant k op.argU32A b1 b2 b3 b4
  else if op.opKind == OP_WIPE_INCOGNITO then wipeIncognitoWorkspace k op.workspaceId
  else bumpAudit k ERR_INVALID_ISOLATION_KEY

def runKernelTrace (k : CamelKernelState) (ops : List CamelTraceOp) : CamelKernelState × List UInt32 :=
  ops.foldl (fun (acc, codes) op => let (nk, c) := kernelStep acc op; (nk, codes ++ [c])) (k, [])

def runKernelState (k : CamelKernelState) : List CamelTraceOp → CamelKernelState
  | [] => k
  | op :: ops => runKernelState (kernelStep k op).1 ops

def kernelStateDigest (k : CamelKernelState) : UInt64 :=
  let h8 := fnvWord (fnvWord (fnvWord (fnvWord (fnvWord (fnvWord (fnvWord (fnvWord FNV64_OFFSET
    k.allowedOps) k.blockedOps) k.sanitizedOps) k.hitlCommits) k.stickyPromotions)
    k.vaultAutofills) k.wxChecksOk) k.incognitoWipes
  let h10 := k.consumedNonces.foldl fnvWord (fnvWord h8 (UInt64.ofNat k.consumedNonces.length))
  let h12 := k.stickyRoutes.foldl
    (fun acc e =>
      fnvWord (fnvWord (fnvWord (fnvWord (fnvWord (fnvWord acc e.workspaceId.toUInt64)
        (if e.isIncognito then 1 else 0)) e.siteHash) e.plane.toUInt64) e.traps.toUInt64) e.copilot.toUInt64)
    (fnvWord h10 (UInt64.ofNat k.stickyRoutes.length))
  k.vaultHandles.foldl
    (fun acc v =>
      fnvWord (fnvWord (fnvWord (fnvWord (fnvWord acc v.workspaceId.toUInt64) v.handleId)
        v.boundSite) v.secretCommit) (if v.revoked then 1 else 0))
    (fnvWord h12 (UInt64.ofNat k.vaultHandles.length))

/-! ## Part 4: Machine-Checked Security Invariants & Master Soundness Proofs (`0 sorry`) -/

@[simp] theorem bumpAudit_snd (k : CamelKernelState) (c : UInt32) : (bumpAudit k c).2 = c := by
  unfold bumpAudit; split <;> rfl

theorem normalize_never_hitl_write (t : UInt32) : normalizeDataTaint t ≠ TAINT_HITL_SIGNED_WRITE := by
  unfold normalizeDataTaint TAINT_SECRET_VAULT TAINT_HITL_SIGNED_WRITE TAINT_SANITIZED_AX
  split
  · decide
  · split
    · decide
    · intro hEq; have : (t == (3 : UInt32)) = true := by simp [hEq]
      contradiction

theorem taint_join_never_forges_hitl_write (a b : UInt32) : taintJoin a b ≠ TAINT_HITL_SIGNED_WRITE := by
  unfold taintJoin; split
  · exact normalize_never_hitl_write a
  · exact normalize_never_hitl_write b

theorem normalize_le_secret_vault (t : UInt32) : normalizeDataTaint t ≤ TAINT_SECRET_VAULT := by
  unfold normalizeDataTaint TAINT_SECRET_VAULT TAINT_HITL_SIGNED_WRITE TAINT_SANITIZED_AX
  split
  · exact Nat.le_refl _
  · rename_i hNotGe; split
    · decide
    · exact Nat.le_of_lt (Nat.lt_of_not_le hNotGe)

theorem taint_join_secret_absorbing (a b : UInt32)
    (hSec : normalizeDataTaint a = TAINT_SECRET_VAULT ∨ normalizeDataTaint b = TAINT_SECRET_VAULT) :
    taintJoin a b = TAINT_SECRET_VAULT := by
  unfold taintJoin
  cases hSec with
  | inl ha => rw [ha]; simp [normalize_le_secret_vault b]
  | inr hb =>
      have hle := normalize_le_secret_vault a
      rw [hb]; split
      · rename_i hge; exact UInt32.le_antisymm hle hge
      · rfl

theorem sanitize_ax_blocks_vault_and_smuggling (k : CamelKernelState) (rawTaint fieldCount : UInt32) (stripped : Bool)
    (hBad : normalizeDataTaint rawTaint = TAINT_SECRET_VAULT ∨ stripped = false) :
    isOkOutcome (sanitizeAx k rawTaint fieldCount stripped).2 = false := by
  unfold sanitizeAx
  cases hBad with
  | inl hV => simp [beq_iff_eq.mpr hV, isOkOutcome, ERR_VAULT_TAINT_IN_AX]
  | inr hS =>
      subst hS; split <;> try split
      all_goals simp [isOkOutcome, ERR_VAULT_TAINT_IN_AX, ERR_AX_SCHEMA_BOUNDS, ERR_AX_SMUGGLING_UNSTRIPPED]

theorem planner_rejects_raw_untrusted_and_vault (k : CamelKernelState) (t : UInt32)
    (hBad : normalizeDataTaint t = TAINT_UNTRUSTED_EXTERNAL ∨ normalizeDataTaint t = TAINT_SECRET_VAULT) :
    isOkOutcome (plannerIngest k t).2 = false := by
  unfold plannerIngest
  cases hBad with
  | inl hU => rw [hU]; simp [TAINT_UNTRUSTED_EXTERNAL, TAINT_SECRET_VAULT, isOkOutcome, ERR_PLANNER_RAW_UNTRUSTED]
  | inr hV => rw [hV]; simp [TAINT_SECRET_VAULT, isOkOutcome, ERR_PLANNER_VAULT_SECRET]

theorem precheck_never_emits_hitl_write (req : EgressWriteReq) (rcpt : HitlReceipt) (c : UInt32)
    (hPre : authorizePreCheck req rcpt = some c) : c ≠ OUT_OK_HITL_SIGNED_WRITE := by
  unfold authorizePreCheck at hPre
  repeat (first
    | (injection hPre with hEq; subst hEq; decide)
    | contradiction
    | (dsimp only at hPre; split at hPre)
    | split at hPre)

theorem verifyHitl_blocks_replay (k : CamelKernelState) (req : EgressWriteReq) (rcpt : HitlReceipt)
    (hReplay : rcpt.nonce ∈ k.consumedNonces) :
    (verifyAndConsumeHitl k req rcpt).2 ≠ OUT_OK_HITL_SIGNED_WRITE := by
  unfold verifyAndConsumeHitl
  have hMem : decide (rcpt.nonce ∈ k.consumedNonces) = true := decide_eq_true hReplay
  split; · rw [bumpAudit_snd]; decide
  split; · rw [bumpAudit_snd]; decide
  split; · rw [bumpAudit_snd]; decide
  split; · rw [bumpAudit_snd]; decide
  split; · rw [bumpAudit_snd]; decide
  split; · rw [bumpAudit_snd]; decide
  simp [hMem, bumpAudit_snd, ERR_HITL_NONCE_REPLAY, OUT_OK_HITL_SIGNED_WRITE]

theorem hitl_nonce_replay_impossible (k : CamelKernelState) (req : EgressWriteReq) (rcpt : HitlReceipt)
    (hReplay : rcpt.nonce ∈ k.consumedNonces) :
    (authorizeRequest k req rcpt).2 ≠ OUT_OK_HITL_SIGNED_WRITE := by
  unfold authorizeRequest
  cases hPre : authorizePreCheck req rcpt with
  | some c => rw [bumpAudit_snd]; exact precheck_never_emits_hitl_write req rcpt c hPre
  | none => exact verifyHitl_blocks_replay k req rcpt hReplay

theorem incognito_key_forbids_disk_write (key : SiteIsolationKey) (hInc : key.isIncognito = true) :
    key.allowsDiskWrite = false := by simp [SiteIsolationKey.allowsDiskWrite, hInc]

theorem incognito_wipe_exact_partition (k : CamelKernelState) (ws : UInt32) (e : StickyRouteEntry) :
    e ∈ (wipeIncognitoWorkspace k ws).1.stickyRoutes ↔
      (e ∈ k.stickyRoutes ∧ ¬(e.workspaceId = ws ∧ e.isIncognito = true)) := by
  unfold wipeIncognitoWorkspace bumpAudit
  have hOk : isOkOutcome OUT_OK_INCOGNITO_WIPED = true := rfl
  simp only [hOk, ↓reduceIte, List.mem_filter]
  constructor
  · intro ⟨hMem, hPred⟩; refine ⟨hMem, fun ⟨hWs, hInc⟩ => ?_⟩; subst hWs; simp [hInc] at hPred
  · intro ⟨hMem, hNotBoth⟩; refine ⟨hMem, ?_⟩
    by_cases hWs : e.workspaceId = ws
    · subst hWs; cases hInc : e.isIncognito
      · simp
      · exfalso; exact hNotBoth ⟨rfl, hInc⟩
    · simp [beq_eq_false_iff_ne.mpr hWs]

theorem unsafe_post_escalation_rejected (k : CamelKernelState) (ws : UInt32) (inc : Bool)
    (scheme : UInt32) (site : UInt64) (traps : UInt32) :
    isOkOutcome (escalateSticky k ws inc scheme site traps false).2 = false := by
  unfold escalateSticky
  split; · simp [isOkOutcome, ERR_VAULT_NOT_NAVIGABLE]
  split; · simp [isOkOutcome, ERR_SOVEREIGN_SCHEME_ISOLATION]
  split; · simp [isOkOutcome, ERR_INVALID_ISOLATION_KEY]
  dsimp only; split
  · simp [isOkOutcome, ERR_EMPTY_ESCALATION_TRAP]
  · simp [isOkOutcome, ERR_UNSAFE_POST_ESCALATION]

theorem vault_zero_raw_secret_leak (k : CamelKernelState) (chan taint : UInt32) (ws : UInt32) (hid top frm : UInt64) :
    isOkOutcome (checkChannelOutput k chan taint true).2 = false ∧
    isOkOutcome (checkChannelOutput k chan TAINT_SECRET_VAULT false).2 = false ∧
    (chan ≠ CHAN_KEYCHAIN_AUTOFILL_SINK → isOkOutcome (autofillVaultHandle k ws hid top frm chan).2 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold checkChannelOutput; simp [isOkOutcome, ERR_CHANNEL_RAW_SECRET_BLOCKED]
  · unfold checkChannelOutput normalizeDataTaint TAINT_SECRET_VAULT; simp [isOkOutcome, ERR_CHANNEL_RAW_SECRET_BLOCKED]
  · intro hNe; unfold autofillVaultHandle
    have hBne : (chan != CHAN_KEYCHAIN_AUTOFILL_SINK) = true := by simp [bne_iff_ne, hNe]
    simp [hBne, isOkOutcome, ERR_VAULT_WRONG_CHANNEL]

theorem dual_plane_wx_sound (k : CamelKernelState) (plane : UInt32) (pw pe mj aj : Bool) :
    (pw = true ∧ pe = true → isOkOutcome (checkWxInvariant k plane pw pe mj aj).2 = false) ∧
    (plane ≠ PLANE_B_RENDERER_HELPER → (mj = true ∨ aj = true ∨ pe = true) →
      isOkOutcome (checkWxInvariant k plane pw pe mj aj).2 = false) := by
  constructor
  · intro ⟨hW, hE⟩; subst hW; subst hE; unfold checkWxInvariant; simp [isOkOutcome, ERR_WX_WRITE_AND_EXEC]
  · intro hPl hJit; unfold checkWxInvariant
    have hPlBne : (plane != PLANE_B_RENDERER_HELPER) = true := by simp [bne_iff_ne, hPl]
    split
    · simp [isOkOutcome, ERR_WX_WRITE_AND_EXEC]
    · rcases hJit with hM | hA | hE
      · subst hM; simp [hPlBne, isOkOutcome, ERR_WX_DUAL_PLANE_JIT_FORBIDDEN]
      · subst hA; simp [hPlBne, isOkOutcome, ERR_WX_DUAL_PLANE_JIT_FORBIDDEN]
      · subst hE; simp [hPlBne, isOkOutcome, ERR_WX_DUAL_PLANE_JIT_FORBIDDEN]

/-! ## Part 5: Master Trace-Inductive Kernel Invariant (`vura_v6_camel_kernel_sound`) -/

def KernelInvariant (k : CamelKernelState) : Prop :=
  k.consumedNonces.Nodup ∧
  (∀ n ∈ k.consumedNonces, n ≠ 0) ∧
  k.consumedNonces.length ≤ MAX_CONSUMED_NONCES ∧
  k.stickyRoutes.length ≤ MAX_STICKY_ROUTES ∧
  (∀ e ∈ k.stickyRoutes, e.plane = PLANE_B ∧ e.siteHash ≠ 0) ∧
  k.vaultHandles.length ≤ MAX_VAULT_HANDLES ∧
  (∀ v ∈ k.vaultHandles, v.handleId ≠ 0 ∧ v.boundSite ≠ 0 ∧ v.secretCommit ≠ 0)

theorem bumpAudit_preserves_inv (k : CamelKernelState) (c : UInt32) (h : KernelInvariant k) :
    KernelInvariant (bumpAudit k c).1 := by unfold bumpAudit; split <;> exact h

theorem verifyHitl_preserves_inv (k : CamelKernelState) (req : EgressWriteReq) (rcpt : HitlReceipt)
    (hInv : KernelInvariant k) : KernelInvariant (verifyAndConsumeHitl k req rcpt).1 := by
  obtain ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩ := hInv
  have hOrig : KernelInvariant k := ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩
  unfold verifyAndConsumeHitl
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  rename_i hNotExp
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  rename_i hNotRep
  apply bumpAudit_preserves_inv
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hNotRep
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hNotExp
  refine ⟨?_, ?_, ?_, hSLen, hSVal, hVLen, hVVal⟩
  · exact List.nodup_append.mpr ⟨hNodup, by simp, fun x hx y hy hxy => by
      simp at hy; subst hy; subst hxy; exact hNotRep.1 hx⟩
  · intro x hx; simp at hx; rcases hx with hOld | hNew
    · exact hNz x hOld
    · subst hNew; exact hNotExp.1.1
  · simp; omega

theorem authorizeRequest_preserves_inv (k : CamelKernelState) (req : EgressWriteReq) (rcpt : HitlReceipt)
    (hInv : KernelInvariant k) : KernelInvariant (authorizeRequest k req rcpt).1 := by
  unfold authorizeRequest
  cases authorizePreCheck req rcpt with
  | some c => exact bumpAudit_preserves_inv k c hInv
  | none => exact verifyHitl_preserves_inv k req rcpt hInv

theorem updateSticky_preserves (es : List StickyRouteEntry) (ws : UInt32) (inc : Bool)
    (site : UInt64) (traps : UInt32) (nh : Bool) (upd : List StickyRouteEntry)
    (hUpd : updateStickyInPlace es ws inc site traps nh = some upd)
    (hValid : ∀ e ∈ es, e.plane = PLANE_B ∧ e.siteHash ≠ 0) :
    upd.length = es.length ∧ (∀ e ∈ upd, e.plane = PLANE_B ∧ e.siteHash ≠ 0) := by
  induction es generalizing upd with
  | nil => simp [updateStickyInPlace] at hUpd
  | cons hd tl ih =>
      unfold updateStickyInPlace at hUpd; split at hUpd
      · injection hUpd with hEq; subst hEq; refine ⟨rfl, fun x hx => ?_⟩
        simp at hx; rcases hx with rfl | hTl
        · exact ⟨rfl, (hValid hd (List.mem_cons_self ..)).2⟩
        · exact hValid x (List.mem_cons.mpr (.inr hTl))
      · split at hUpd
        · rename_i tailUpd hRec; injection hUpd with hEq; subst hEq
          have ⟨hLen, hTlVal⟩ := ih tailUpd hRec (fun x hx => hValid x (List.mem_cons.mpr (.inr hx)))
          refine ⟨by simp [hLen], fun x hx => ?_⟩
          simp at hx; rcases hx with rfl | hTl
          · exact hValid x (List.mem_cons_self ..)
          · exact hTlVal x hTl
        · contradiction

theorem resumeSticky_preserves (es : List StickyRouteEntry) (ws : UInt32) (inc : Bool)
    (site : UInt64) (upd : List StickyRouteEntry)
    (hRes : resumeStickyList es ws inc site = some upd)
    (hValid : ∀ e ∈ es, e.plane = PLANE_B ∧ e.siteHash ≠ 0) :
    upd.length = es.length ∧ (∀ e ∈ upd, e.plane = PLANE_B ∧ e.siteHash ≠ 0) := by
  induction es generalizing upd with
  | nil => simp [resumeStickyList] at hRes
  | cons hd tl ih =>
      unfold resumeStickyList at hRes; split at hRes
      · injection hRes with hEq; subst hEq; refine ⟨rfl, fun x hx => ?_⟩
        simp at hx; rcases hx with rfl | hTl
        · exact ⟨(hValid hd (List.mem_cons_self ..)).1, (hValid hd (List.mem_cons_self ..)).2⟩
        · exact hValid x (List.mem_cons.mpr (.inr hTl))
      · split at hRes
        · rename_i tailUpd hRec; injection hRes with hEq; subst hEq
          have ⟨hLen, hTlVal⟩ := ih tailUpd hRec (fun x hx => hValid x (List.mem_cons.mpr (.inr hx)))
          refine ⟨by simp [hLen], fun x hx => ?_⟩
          simp at hx; rcases hx with rfl | hTl
          · exact hValid x (List.mem_cons_self ..)
          · exact hTlVal x hTl
        · contradiction

theorem revokeVault_preserves (vs : List VaultHandleEntry) (ws : UInt32) (hid : UInt64)
    (upd : List VaultHandleEntry) (hRev : revokeVaultList vs ws hid = some upd)
    (hValid : ∀ v ∈ vs, v.handleId ≠ 0 ∧ v.boundSite ≠ 0 ∧ v.secretCommit ≠ 0) :
    upd.length = vs.length ∧ (∀ v ∈ upd, v.handleId ≠ 0 ∧ v.boundSite ≠ 0 ∧ v.secretCommit ≠ 0) := by
  induction vs generalizing upd with
  | nil => simp [revokeVaultList] at hRev
  | cons hd tl ih =>
      unfold revokeVaultList at hRev; split at hRev
      · injection hRev with hEq; subst hEq; refine ⟨rfl, fun x hx => ?_⟩
        simp at hx; rcases hx with rfl | hTl
        · have hv0 := hValid hd (List.mem_cons_self ..); exact ⟨hv0.1, hv0.2.1, hv0.2.2⟩
        · exact hValid x (List.mem_cons.mpr (.inr hTl))
      · split at hRev
        · rename_i tailUpd hRec; injection hRev with hEq; subst hEq
          have ⟨hLen, hTlVal⟩ := ih tailUpd hRec (fun x hx => hValid x (List.mem_cons.mpr (.inr hx)))
          refine ⟨by simp [hLen], fun x hx => ?_⟩
          simp at hx; rcases hx with rfl | hTl
          · exact hValid x (List.mem_cons_self ..)
          · exact hTlVal x hTl
        · contradiction

theorem escalateSticky_preserves_inv (k : CamelKernelState) (ws : UInt32) (inc : Bool)
    (scheme : UInt32) (site : UInt64) (trapMask : UInt32) (idemp : Bool)
    (hInv : KernelInvariant k) : KernelInvariant (escalateSticky k ws inc scheme site trapMask idemp).1 := by
  obtain ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩ := hInv
  have hOrig : KernelInvariant k := ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩
  unfold escalateSticky
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  rename_i _ _ hValidSS
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hValidSS
  dsimp only
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split
  · rename_i upd hUpd
    have ⟨hLen, hUpdVal⟩ := updateSticky_preserves _ _ _ _ _ _ _ hUpd hSVal
    exact bumpAudit_preserves_inv _ _ ⟨hNodup, hNz, hNLen, by dsimp; omega, hUpdVal, hVLen, hVVal⟩
  · split; · exact bumpAudit_preserves_inv _ _ hOrig
    rename_i hNotFull; simp only [decide_eq_true_eq] at hNotFull
    apply bumpAudit_preserves_inv
    refine ⟨hNodup, hNz, hNLen, by simp; omega, fun x hx => ?_, hVLen, hVVal⟩
    simp at hx; rcases hx with hOld | rfl
    · exact hSVal x hOld
    · exact ⟨rfl, hValidSS.2⟩

theorem registerVault_preserves_inv (k : CamelKernelState) (ws : UInt32)
    (hid bsite scom : UInt64) (hInv : KernelInvariant k) :
    KernelInvariant (registerVaultHandle k ws hid bsite scom).1 := by
  obtain ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩ := hInv
  have hOrig : KernelInvariant k := ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩
  unfold registerVaultHandle
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  rename_i hArgs; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hArgs
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  rename_i hNotFull; simp only [decide_eq_true_eq] at hNotFull
  apply bumpAudit_preserves_inv
  refine ⟨hNodup, hNz, hNLen, hSLen, hSVal, by simp; omega, fun v hv => ?_⟩
  simp at hv; rcases hv with hOld | rfl
  · exact hVVal v hOld
  · exact ⟨hArgs.1.1, hArgs.1.2, hArgs.2⟩

theorem sanitizeAx_preserves_inv (k : CamelKernelState) (rt fc : UInt32) (st : Bool)
    (hInv : KernelInvariant k) : KernelInvariant (sanitizeAx k rt fc st).1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hInv
  have hOrig : KernelInvariant k := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold sanitizeAx
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split <;> exact bumpAudit_preserves_inv _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem autofillVault_preserves_inv (k : CamelKernelState) (ws : UInt32) (hid top frm : UInt64)
    (ch : UInt32) (hInv : KernelInvariant k) : KernelInvariant (autofillVaultHandle k ws hid top frm ch).1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hInv
  have hOrig : KernelInvariant k := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold autofillVaultHandle
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split
  · exact bumpAudit_preserves_inv _ _ hOrig
  · split; · exact bumpAudit_preserves_inv _ _ hOrig
    split <;> exact bumpAudit_preserves_inv _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem checkWx_preserves_inv (k : CamelKernelState) (pl : UInt32) (pw pe mj aj : Bool)
    (hInv : KernelInvariant k) : KernelInvariant (checkWxInvariant k pl pw pe mj aj).1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hInv
  have hOrig : KernelInvariant k := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold checkWxInvariant
  split; · exact bumpAudit_preserves_inv _ _ hOrig
  split <;> exact bumpAudit_preserves_inv _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem resumeCopilot_preserves_inv (k : CamelKernelState) (ws : UInt32) (inc : Bool) (site : UInt64)
    (hInv : KernelInvariant k) : KernelInvariant (resumeCopilot k ws inc site).1 := by
  obtain ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩ := hInv
  have hOrig : KernelInvariant k := ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩
  unfold resumeCopilot; split
  · exact bumpAudit_preserves_inv _ _ hOrig
  · split
    · rename_i upd hRes
      have ⟨hLen, hResVal⟩ := resumeSticky_preserves _ _ _ _ _ hRes hSVal
      exact bumpAudit_preserves_inv _ _ ⟨hNodup, hNz, hNLen, by dsimp; omega, hResVal, hVLen, hVVal⟩
    · exact bumpAudit_preserves_inv _ _ hOrig

theorem revokeVault_preserves_inv (k : CamelKernelState) (ws : UInt32) (hid : UInt64)
    (hInv : KernelInvariant k) : KernelInvariant (revokeVaultHandle k ws hid).1 := by
  obtain ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩ := hInv
  have hOrig : KernelInvariant k := ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩
  unfold revokeVaultHandle; split
  · exact bumpAudit_preserves_inv _ _ hOrig
  · split
    · rename_i upd hRev
      have ⟨hLen, hRevVal⟩ := revokeVault_preserves _ _ _ _ hRev hVVal
      exact bumpAudit_preserves_inv _ _ ⟨hNodup, hNz, hNLen, hSLen, hSVal, by dsimp; omega, hRevVal⟩
    · exact bumpAudit_preserves_inv _ _ hOrig

theorem resolveRoute_preserves_inv (k : CamelKernelState) (ws : UInt32) (inc : Bool) (sc : UInt32) (st : UInt64)
    (hInv : KernelInvariant k) : KernelInvariant (resolveRoute k ws inc sc st).1 := by
  unfold resolveRoute
  split; · exact bumpAudit_preserves_inv _ _ hInv
  split; · exact bumpAudit_preserves_inv _ _ hInv
  split; · exact bumpAudit_preserves_inv _ _ hInv
  split
  · split <;> exact bumpAudit_preserves_inv _ _ hInv
  · exact bumpAudit_preserves_inv _ _ hInv

theorem wipeIncognito_preserves_inv (k : CamelKernelState) (ws : UInt32)
    (hInv : KernelInvariant k) : KernelInvariant (wipeIncognitoWorkspace k ws).1 := by
  obtain ⟨hNodup, hNz, hNLen, hSLen, hSVal, hVLen, hVVal⟩ := hInv
  unfold wipeIncognitoWorkspace; apply bumpAudit_preserves_inv
  refine ⟨hNodup, hNz, hNLen, Nat.le_trans (List.length_filter_le _ _) hSLen, ?_, hVLen, hVVal⟩
  intro x hx; exact hSVal x (List.mem_filter.mp hx).1

theorem plannerIngest_preserves_inv (k : CamelKernelState) (t : UInt32)
    (hInv : KernelInvariant k) : KernelInvariant (plannerIngest k t).1 := by
  unfold plannerIngest; dsimp only; split
  · exact bumpAudit_preserves_inv _ _ hInv
  · split <;> exact bumpAudit_preserves_inv _ _ hInv

theorem checkChannel_preserves_inv (k : CamelKernelState) (ch pt : UInt32) (rs : Bool)
    (hInv : KernelInvariant k) : KernelInvariant (checkChannelOutput k ch pt rs).1 := by
  unfold checkChannelOutput; dsimp only; split
  · exact bumpAudit_preserves_inv _ _ hInv
  · split <;> exact bumpAudit_preserves_inv _ _ hInv

theorem kernelStep_preserves_invariant (k : CamelKernelState) (op : CamelTraceOp)
    (hInv : KernelInvariant k) : KernelInvariant (kernelStep k op).1 := by
  unfold kernelStep; dsimp only
  cases op.opKind == OP_SANITIZE_AX
  · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_PLANNER_INGEST
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_AUTHORIZE_REQUEST
      · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_RESOLVE_ROUTE
        · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_ESCALATE_STICKY
          · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_RESUME_COPILOT
            · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_REGISTER_VAULT
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_REVOKE_VAULT
                · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_AUTOFILL_VAULT
                  · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_CHECK_CHANNEL
                    · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_CHECK_WX
                      · simp only [Bool.false_eq_true, ↓reduceIte]; cases op.opKind == OP_WIPE_INCOGNITO
                        · simp only [Bool.false_eq_true, ↓reduceIte]; exact bumpAudit_preserves_inv _ _ hInv
                        · simp only [↓reduceIte]; exact wipeIncognito_preserves_inv k _ hInv
                      · simp only [↓reduceIte]; exact checkWx_preserves_inv k _ _ _ _ _ hInv
                    · simp only [↓reduceIte]; exact checkChannel_preserves_inv k _ _ _ hInv
                  · simp only [↓reduceIte]; exact autofillVault_preserves_inv k _ _ _ _ _ hInv
                · simp only [↓reduceIte]; exact revokeVault_preserves_inv k _ _ hInv
              · simp only [↓reduceIte]; exact registerVault_preserves_inv k _ _ _ _ hInv
            · simp only [↓reduceIte]; exact resumeCopilot_preserves_inv k _ _ _ hInv
          · simp only [↓reduceIte]; exact escalateSticky_preserves_inv k _ _ _ _ _ _ hInv
        · simp only [↓reduceIte]; exact resolveRoute_preserves_inv k _ _ _ _ hInv
      · simp only [↓reduceIte]; exact authorizeRequest_preserves_inv k _ _ hInv
    · simp only [↓reduceIte]; exact plannerIngest_preserves_inv k _ hInv
  · simp only [↓reduceIte]; exact sanitizeAx_preserves_inv k _ _ _ hInv

theorem vura_v6_camel_kernel_sound (ops : List CamelTraceOp) :
    KernelInvariant (runKernelState kernelNew ops) := by
  have hInit : KernelInvariant kernelNew := by
    refine ⟨List.nodup_nil, ?_, by decide, by decide, ?_, by decide, ?_⟩
    · intro n hn; cases hn
    · intro e he; cases he
    · intro v hv; cases hv
  suffices hGen : ∀ k, KernelInvariant k → KernelInvariant (runKernelState k ops) from hGen kernelNew hInit
  induction ops with
  | nil => intro k hk; exact hk
  | cons op rest ih => intro k hk; exact ih (kernelStep k op).1 (kernelStep_preserves_invariant k op hk)

end Specs.VuraV6CamelKernel
