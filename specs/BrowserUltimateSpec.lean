-- SPDX-License-Identifier: Apache-2.0 OR CC0-1.0
-- Public Formal Specification Mirror (weiyangzen/vura) — Zero Proprietary Source.
-- Vura v5.0 Sovereign Native Browser (Arch 4S) — Formal Security, Scheme Isolation & W^X Kernel Spec
-- Pure Lean 4.34 (Init only, zero Mathlib, zero sorry, zero custom axioms, `leanchecker` verified).
-- Preserves full v4.1 lineage definitions for `Proofs.BrowserUltimate` (`C-V41-LINEAGE`) and proves
-- the complete Vura v5.0 3-Plane Arch 4S kernel (`Specs.BrowserUltimateSpec.V5`):
--   1. Strict `vura://` privileged 1P scheme isolation from `vrb://` 3P `.vrb` packages (`0` escalation).
--   2. Unconditional hardware W^X `allow-jit=false / ACG=true`, `0` `MAP_JIT`/RWX pages, 16-byte
--      64-bit `JSValue` (`JS_NAN_BOXING=false`), & `0` `libcef` across BOTH Plane A (`vura-desktop`)
--      AND Plane C (`vura` / `VuraEngine`), plus SOP-safe `JS_ResetGlobalWatermark`.
--   3. All 10 inherited CaMeL IFC / Vault / HITL / OOPIF / Incognito zero-residue & liveness theorems.

namespace Specs.BrowserUltimateSpec

inductive ExecPlane where
  | planeAKernel | planeAKernelTask | planeAFirstPartyPanel | planeAThirdPartyVrb
  | planeBCefHost | planeBCefRenderer | planeBMv3Extension | planeBDataDecoder
  deriving DecidableEq, Repr

def ExecPlane.isPlaneB : ExecPlane → Bool
  | .planeBCefHost => true | .planeBCefRenderer => true
  | .planeBMv3Extension => true | .planeBDataDecoder => true | _ => false

def ExecPlane.canReadRawVault : ExecPlane → Bool
  | .planeAKernel => true | .planeAKernelTask => true | _ => false

def ExecPlane.canCommitWebDoc : ExecPlane → Bool
  | .planeAKernel => false | .planeAKernelTask => false | .planeBCefHost => false | _ => true

def ExecPlane.canPerformPrivilegedMutation : ExecPlane → Bool
  | .planeAKernel => true | .planeAKernelTask => true | .planeAFirstPartyPanel => true | _ => false

inductive Integrity where
  | trustedUser | sanitizedSchema | untrustedWeb | untrustedMail
  deriving DecidableEq, Repr

def Integrity.isUntrusted : Integrity → Bool
  | .untrustedWeb => true | .untrustedMail => true | _ => false

def Integrity.join (a b : Integrity) : Integrity :=
  match a, b with
  | .untrustedMail, _ => .untrustedMail | _, .untrustedMail => .untrustedMail
  | .untrustedWeb, _ => .untrustedWeb | _, .untrustedWeb => .untrustedWeb
  | .sanitizedSchema, _ => .sanitizedSchema | _, .sanitizedSchema => .sanitizedSchema
  | .trustedUser, .trustedUser => .trustedUser

inductive Confidentiality where
  | publicData | workspaceInternal | sensitiveMail | secretVault
  deriving DecidableEq, Repr

def Confidentiality.isConfidential : Confidentiality → Bool
  | .publicData => false | _ => true

def Confidentiality.join (a b : Confidentiality) : Confidentiality :=
  match a, b with
  | .secretVault, _ => .secretVault | _, .secretVault => .secretVault
  | .sensitiveMail, _ => .sensitiveMail | _, .sensitiveMail => .sensitiveMail
  | .workspaceInternal, _ => .workspaceInternal | _, .workspaceInternal => .workspaceInternal
  | .publicData, .publicData => .publicData

structure Label where
  integrity : Integrity
  confidentiality : Confidentiality
  deriving DecidableEq, Repr

def Label.join (a b : Label) : Label :=
  { integrity := a.integrity.join b.integrity, confidentiality := a.confidentiality.join b.confidentiality }

def defaultTaintForPlane : ExecPlane → Label
  | .planeAKernel => { integrity := .trustedUser, confidentiality := .publicData }
  | .planeAKernelTask => { integrity := .trustedUser, confidentiality := .publicData }
  | .planeAFirstPartyPanel => { integrity := .trustedUser, confidentiality := .workspaceInternal }
  | .planeAThirdPartyVrb => { integrity := .untrustedWeb, confidentiality := .publicData }
  | .planeBCefHost => { integrity := .untrustedWeb, confidentiality := .publicData }
  | .planeBCefRenderer => { integrity := .untrustedWeb, confidentiality := .publicData }
  | .planeBMv3Extension => { integrity := .untrustedWeb, confidentiality := .publicData }
  | .planeBDataDecoder => { integrity := .untrustedWeb, confidentiality := .publicData }

structure SitePrincipal where
  siteId : Nat
  coopGroupId : Nat
  deriving DecidableEq, Repr

inductive ProcessLock where
  | unlocked
  | locked (principal : SitePrincipal)
  deriving DecidableEq, Repr

structure PartitionKey where
  profileId : Nat
  isIncognito : Bool
  workspaceId : Nat
  topLevelSiteId : Nat
  deriving DecidableEq, Repr

def isTargetIncognitoPair (profileId : Nat) (p : Nat) (inc : Bool) : Bool := (p == profileId) && inc
def isTargetIncognito (profileId : Nat) (part : PartitionKey) : Bool :=
  isTargetIncognitoPair profileId part.profileId part.isIncognito

structure ProcessRecord where
  pid : Nat
  plane : ExecPlane
  lock : ProcessLock
  partition : PartitionKey
  taint : Label
  deriving DecidableEq, Repr

structure PendingNav where
  navId : Nat
  targetPrincipal : SitePrincipal
  targetPartition : PartitionKey
  contentLabel : Label
  corbOrbAllowed : Bool
  browserValidated : Bool
  deriving DecidableEq, Repr

inductive HwAuthAlg where
  | es256SecureEnclave | ed25519HardwareKey
  deriving DecidableEq, Repr

inductive HitlActionKind where
  | egress | mutation | autofillVault | extensionInstall
  deriving DecidableEq, Repr

structure HitlReceipt where
  alg : HwAuthAlg
  actionKind : HitlActionKind
  keyId : Nat
  nonce : Nat
  payloadHash : Nat
  destSiteId : Nat
  sigVerified : Bool
  deriving DecidableEq, Repr

structure VaultItem where
  itemId : Nat
  ownerPartition : PartitionKey
  confidentiality : Confidentiality
  deriving DecidableEq, Repr

structure CommittedDoc where
  pid : Nat
  principal : SitePrincipal
  partition : PartitionKey
  parentPartition : Option PartitionKey
  deriving DecidableEq, Repr

structure VaultAccessLog where
  pid : Nat
  plane : ExecPlane
  itemId : Nat
  reqProfileId : Nat
  reqIncognito : Bool
  itemOwnerPartition : PartitionKey
  deriving DecidableEq, Repr

structure StorageAccessLog where
  pid : Nat
  procPartition : PartitionKey
  targetPartition : PartitionKey
  deriving DecidableEq, Repr

structure EgressLog where
  sourcePid : Nat
  sourcePartition : PartitionKey
  reqProfileId : Nat
  reqIncognito : Bool
  taint : Label
  payloadHash : Nat
  destSiteId : Nat
  hitlNonce : Option Nat
  hitlKeyId : Option Nat
  deriving DecidableEq, Repr

structure WriteLog where
  sourcePid : Nat
  sourcePlane : ExecPlane
  sourcePartition : PartitionKey
  targetProfileId : Nat
  targetIncognito : Bool
  topLevelOriginVerified : Bool
  sourceTaint : Label
  actionKind : HitlActionKind
  payloadHash : Nat
  destSiteId : Nat
  nonce : Nat
  keyId : Nat
  deriving DecidableEq, Repr

structure KernelState where
  processes : List ProcessRecord
  allocatedPids : List Nat
  pendingNavs : List PendingNav
  committedDocs : List CommittedDoc
  vaultItems : List VaultItem
  initialTrustedKeys : List Nat
  trustedKeyIds : List Nat
  consumedNonces : List Nat
  vaultLogs : List VaultAccessLog
  storageLogs : List StorageAccessLog
  egressLogs : List EgressLog
  writeLogs : List WriteLog
  deriving DecidableEq, Repr

def KernelState.init (kernelProfileId : Nat) (trustedKeys : List Nat) (vault : List VaultItem) : KernelState :=
  { processes := [ { pid := 0, plane := .planeAKernel, lock := .unlocked
                   , partition := { profileId := kernelProfileId, isIncognito := false, workspaceId := 0, topLevelSiteId := 0 }
                   , taint := defaultTaintForPlane .planeAKernel } ]
  , allocatedPids := [0], pendingNavs := [], committedDocs := [], vaultItems := vault
  , initialTrustedKeys := trustedKeys, trustedKeyIds := trustedKeys, consumedNonces := []
  , vaultLogs := [], storageLogs := [], egressLogs := [], writeLogs := [] }

def findProcess (ps : List ProcessRecord) (pid : Nat) : Option ProcessRecord := ps.find? (fun p => p.pid == pid)
def findPendingNav (ns : List PendingNav) (navId : Nat) : Option PendingNav := ns.find? (fun n => n.navId == navId)
def findDocByPid (ds : List CommittedDoc) (pid : Nat) : Option CommittedDoc := ds.find? (fun d => d.pid == pid)
def findVaultItem (vs : List VaultItem) (itemId : Nat) : Option VaultItem := vs.find? (fun v => v.itemId == itemId)

def hasActiveTopLevelDocForSite (ds : List CommittedDoc) (destSiteId targetProfileId : Nat) (targetIncognito : Bool) : Bool :=
  ds.any (fun d => d.parentPartition.isNone && (d.principal.siteId == destSiteId) &&
    (d.partition.profileId == targetProfileId) && (d.partition.isIncognito == targetIncognito))

def lockOne (pid : Nat) (principal : SitePrincipal) (p : ProcessRecord) : ProcessRecord :=
  if p.pid == pid then
    match p.lock with | .unlocked => { p with lock := .locked principal } | .locked existing => { p with lock := .locked existing }
  else p

def setProcessLock (ps : List ProcessRecord) (pid : Nat) (principal : SitePrincipal) : List ProcessRecord := ps.map (lockOne pid principal)
def taintOne (pid : Nat) (added : Label) (p : ProcessRecord) : ProcessRecord :=
  if p.pid == pid then { p with taint := p.taint.join added } else p
def joinProcessTaint (ps : List ProcessRecord) (pid : Nat) (added : Label) : List ProcessRecord := ps.map (taintOne pid added)
def removePendingNav (ns : List PendingNav) (navId : Nat) : List PendingNav := ns.filter (fun n => n.navId != navId)

inductive KernelOp where
  | spawnProcess (pid : Nat) (plane : ExecPlane) (partition : PartitionKey)
  | terminateProcess (pid : Nat)
  | lockProcess (pid : Nat) (principal : SitePrincipal)
  | registerPendingNav (nav : PendingNav)
  | redirectPendingNav (navId : Nat) (newPrincipal : SitePrincipal) (newPartition : PartitionKey)
      (newLabel : Label) (newCorbAllowed : Bool) (browserValidated : Bool)
  | commitNav (pid : Nat) (navId : Nat)
  | commitSubframeOopif (parentPid : Nat) (childPid : Nat) (navId : Nat)
  | readStorage (pid : Nat) (targetPartition : PartitionKey) (dataLabel : Label)
  | readVault (pid : Nat) (itemId : Nat) (reqProfileId : Nat) (reqIncognito : Bool)
  | emitEgress (pid : Nat) (payloadHash : Nat) (destSiteId : Nat)
      (reqProfileId : Nat) (reqIncognito : Bool) (receipt : Option HitlReceipt)
  | performMutation (pid : Nat) (actionKind : HitlActionKind) (payloadHash : Nat) (destSiteId : Nat)
      (targetProfileId : Nat) (targetIncognito : Bool) (receipt : HitlReceipt)
  | revokeKey (keyId : Nat)
  | purgeIncognitoPartition (profileId : Nat)
  deriving DecidableEq, Repr

inductive OpDecision where | allowed | rejected deriving DecidableEq, Repr

structure StepOut where
  decision : OpDecision
  state : KernelState
  deriving DecidableEq, Repr

def validHitlFor (s : KernelState) (kind : HitlActionKind) (payloadHash destSiteId : Nat) (r : HitlReceipt) : Bool :=
  r.sigVerified && (r.actionKind == kind) && (r.payloadHash == payloadHash) &&
  (r.destSiteId == destSiteId) && s.trustedKeyIds.contains r.keyId && !(s.consumedNonces.contains r.nonce)

def kernelStep (s : KernelState) (op : KernelOp) : StepOut :=
  match op with
  | .spawnProcess pid plane partition =>
    if s.allocatedPids.contains pid || plane == .planeAKernel then { decision := .rejected, state := s }
    else
      let newProc : ProcessRecord := { pid := pid, plane := plane, lock := .unlocked, partition := partition, taint := defaultTaintForPlane plane }
      { decision := .allowed, state := { s with processes := newProc :: s.processes, allocatedPids := pid :: s.allocatedPids } }
  | .terminateProcess pid =>
    match findProcess s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if proc.plane == .planeAKernel then { decision := .rejected, state := s }
      else { decision := .allowed, state := { s with processes := s.processes.filter (fun p => p.pid != pid), committedDocs := s.committedDocs.filter (fun d => d.pid != pid) } }
  | .lockProcess pid principal =>
    match findProcess s.processes pid with
    | none => { decision := .rejected, state := s }
    | some p =>
      if !p.plane.canCommitWebDoc then { decision := .rejected, state := s }
      else match p.lock with
        | .unlocked => { decision := .allowed, state := { s with processes := setProcessLock s.processes pid principal } }
        | .locked existing => if existing == principal then { decision := .allowed, state := s } else { decision := .rejected, state := s }
  | .registerPendingNav nav =>
    if !nav.browserValidated || (findPendingNav s.pendingNavs nav.navId).isSome then { decision := .rejected, state := s }
    else { decision := .allowed, state := { s with pendingNavs := nav :: s.pendingNavs } }
  | .redirectPendingNav navId newPrincipal newPartition newLabel newCorbAllowed browserValidated =>
    match findPendingNav s.pendingNavs navId with
    | none => { decision := .rejected, state := s }
    | some oldNav =>
      let sameContainer : Bool := (newPartition.profileId == oldNav.targetPartition.profileId) &&
        (newPartition.isIncognito == oldNav.targetPartition.isIncognito) && (newPartition.workspaceId == oldNav.targetPartition.workspaceId)
      if !browserValidated || !sameContainer then { decision := .rejected, state := { s with pendingNavs := removePendingNav s.pendingNavs navId } }
      else
        let updated : PendingNav := { navId := navId, targetPrincipal := newPrincipal, targetPartition := newPartition, contentLabel := newLabel, corbOrbAllowed := newCorbAllowed, browserValidated := true }
        { decision := .allowed, state := { s with pendingNavs := updated :: removePendingNav s.pendingNavs navId } }
  | .commitNav pid navId =>
    match findProcess s.processes pid, findPendingNav s.pendingNavs navId with
    | some proc, some nav =>
      if !proc.plane.canCommitWebDoc || !nav.browserValidated || !nav.corbOrbAllowed then { decision := .rejected, state := s }
      else if proc.partition != nav.targetPartition then { decision := .rejected, state := s }
      else match proc.lock with
        | .locked lockedPrincipal =>
          if lockedPrincipal == nav.targetPrincipal then
            let doc : CommittedDoc := { pid := pid, principal := nav.targetPrincipal, partition := nav.targetPartition, parentPartition := none }
            { decision := .allowed, state := { s with processes := joinProcessTaint s.processes pid nav.contentLabel, pendingNavs := removePendingNav s.pendingNavs navId, committedDocs := doc :: s.committedDocs } }
          else { decision := .rejected, state := s }
        | .unlocked => { decision := .rejected, state := s }
    | _, _ => { decision := .rejected, state := s }
  | .commitSubframeOopif parentPid childPid navId =>
    match findDocByPid s.committedDocs parentPid, findProcess s.processes childPid, findPendingNav s.pendingNavs navId with
    | some parentDoc, some childProc, some nav =>
      if !childProc.plane.canCommitWebDoc || !nav.browserValidated || !nav.corbOrbAllowed then { decision := .rejected, state := s }
      else if nav.targetPartition != parentDoc.partition then { decision := .rejected, state := s }
      else if childProc.partition != nav.targetPartition then { decision := .rejected, state := s }
      else match childProc.lock with
        | .locked lockedPrincipal =>
          if lockedPrincipal == nav.targetPrincipal then
            let doc : CommittedDoc := { pid := childPid, principal := nav.targetPrincipal, partition := nav.targetPartition, parentPartition := some parentDoc.partition }
            { decision := .allowed, state := { s with processes := joinProcessTaint s.processes childPid nav.contentLabel, pendingNavs := removePendingNav s.pendingNavs navId, committedDocs := doc :: s.committedDocs } }
          else { decision := .rejected, state := s }
        | .unlocked => { decision := .rejected, state := s }
    | _, _, _ => { decision := .rejected, state := s }
  | .readStorage pid targetPartition dataLabel =>
    match findProcess s.processes pid with
    | some proc =>
      if proc.plane.canReadRawVault && dataLabel.integrity.isUntrusted then { decision := .rejected, state := s }
      else if proc.partition == targetPartition then
        let log : StorageAccessLog := { pid := pid, procPartition := proc.partition, targetPartition := targetPartition }
        { decision := .allowed, state := { s with processes := joinProcessTaint s.processes pid dataLabel, storageLogs := log :: s.storageLogs } }
      else { decision := .rejected, state := s }
    | none => { decision := .rejected, state := s }
  | .readVault pid itemId reqProfileId reqIncognito =>
    match findProcess s.processes pid, findVaultItem s.vaultItems itemId with
    | some proc, some item =>
      if !proc.plane.canReadRawVault then { decision := .rejected, state := s }
      else if (item.ownerPartition.profileId != reqProfileId) || (item.ownerPartition.isIncognito != reqIncognito) then { decision := .rejected, state := s }
      else if (proc.plane == .planeAKernelTask) && ((proc.partition.profileId != reqProfileId) || (proc.partition.isIncognito != reqIncognito)) then { decision := .rejected, state := s }
      else
        let vaultLabel : Label := { integrity := .trustedUser, confidentiality := item.confidentiality }
        let log : VaultAccessLog := { pid := pid, plane := proc.plane, itemId := itemId, reqProfileId := reqProfileId, reqIncognito := reqIncognito, itemOwnerPartition := item.ownerPartition }
        { decision := .allowed, state := { s with processes := joinProcessTaint s.processes pid vaultLabel, vaultLogs := log :: s.vaultLogs } }
    | _, _ => { decision := .rejected, state := s }
  | .emitEgress pid payloadHash destSiteId reqProfileId reqIncognito mReceipt =>
    match findProcess s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if proc.taint.integrity.isUntrusted then { decision := .rejected, state := s }
      else if (!proc.plane.canReadRawVault) && ((proc.partition.profileId != reqProfileId) || (proc.partition.isIncognito != reqIncognito)) then { decision := .rejected, state := s }
      else if proc.taint.confidentiality.isConfidential then
        match mReceipt with
        | none => { decision := .rejected, state := s }
        | some r =>
          if validHitlFor s .egress payloadHash destSiteId r then
            let ev : EgressLog := { sourcePid := pid, sourcePartition := proc.partition, reqProfileId := reqProfileId, reqIncognito := reqIncognito, taint := proc.taint, payloadHash := payloadHash, destSiteId := destSiteId, hitlNonce := some r.nonce, hitlKeyId := some r.keyId }
            { decision := .allowed, state := { s with consumedNonces := r.nonce :: s.consumedNonces, egressLogs := ev :: s.egressLogs } }
          else { decision := .rejected, state := s }
      else
        let ev : EgressLog := { sourcePid := pid, sourcePartition := proc.partition, reqProfileId := reqProfileId, reqIncognito := reqIncognito, taint := proc.taint, payloadHash := payloadHash, destSiteId := destSiteId, hitlNonce := none, hitlKeyId := none }
        { decision := .allowed, state := { s with egressLogs := ev :: s.egressLogs } }
  | .performMutation pid actionKind payloadHash destSiteId targetProfileId targetIncognito receipt =>
    match findProcess s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if actionKind == .egress then { decision := .rejected, state := s }
      else if !proc.plane.canPerformPrivilegedMutation || proc.taint.integrity.isUntrusted then { decision := .rejected, state := s }
      else if (actionKind == .autofillVault) && !proc.plane.canReadRawVault then { decision := .rejected, state := s }
      else if (!proc.plane.canReadRawVault) && ((proc.partition.profileId != targetProfileId) || (proc.partition.isIncognito != targetIncognito)) then { decision := .rejected, state := s }
      else
        let topDocOk : Bool := hasActiveTopLevelDocForSite s.committedDocs destSiteId targetProfileId targetIncognito
        if (actionKind == .autofillVault) && !topDocOk then { decision := .rejected, state := s }
        else if validHitlFor s actionKind payloadHash destSiteId receipt then
          let w : WriteLog := { sourcePid := pid, sourcePlane := proc.plane, sourcePartition := proc.partition, targetProfileId := targetProfileId, targetIncognito := targetIncognito, topLevelOriginVerified := topDocOk, sourceTaint := proc.taint, actionKind := actionKind, payloadHash := payloadHash, destSiteId := destSiteId, nonce := receipt.nonce, keyId := receipt.keyId }
          { decision := .allowed, state := { s with consumedNonces := receipt.nonce :: s.consumedNonces, writeLogs := w :: s.writeLogs } }
        else { decision := .rejected, state := s }
  | .revokeKey keyId =>
    { decision := .allowed, state := { s with trustedKeyIds := s.trustedKeyIds.filter (fun k => k != keyId) } }
  | .purgeIncognitoPartition profileId =>
    { decision := .allowed
    , state := { s with
        processes := s.processes.filter (fun p => !isTargetIncognito profileId p.partition)
      , pendingNavs := s.pendingNavs.filter (fun n => !isTargetIncognito profileId n.targetPartition)
      , committedDocs := s.committedDocs.filter (fun d => !isTargetIncognito profileId d.partition)
      , vaultItems := s.vaultItems.filter (fun v => !isTargetIncognito profileId v.ownerPartition)
      , vaultLogs := s.vaultLogs.filter (fun vl => !(isTargetIncognito profileId vl.itemOwnerPartition || isTargetIncognitoPair profileId vl.reqProfileId vl.reqIncognito))
      , storageLogs := s.storageLogs.filter (fun sl => !isTargetIncognito profileId sl.targetPartition)
      , egressLogs := s.egressLogs.filter (fun el => !(isTargetIncognito profileId el.sourcePartition || isTargetIncognitoPair profileId el.reqProfileId el.reqIncognito))
      , writeLogs := s.writeLogs.filter (fun wl => !(isTargetIncognito profileId wl.sourcePartition || isTargetIncognitoPair profileId wl.targetProfileId wl.targetIncognito)) } }

def runTrace (s : KernelState) : List KernelOp → KernelState
  | [] => s | op :: rest => runTrace (kernelStep s op).state rest

def UniquePids (s : KernelState) : Prop :=
  (∀ p1 ∈ s.processes, ∀ p2 ∈ s.processes, p1.pid = p2.pid → p1 = p2) ∧
  (∀ p ∈ s.processes, p.pid ∈ s.allocatedPids) ∧
  (∃ pk ∈ s.processes, pk.pid = 0 ∧ pk.plane = .planeAKernel ∧ pk.partition.isIncognito = false)

def DocsRespectProcessLock (s : KernelState) : Prop :=
  ∀ d ∈ s.committedDocs,
    (∃ p ∈ s.processes, p.pid = d.pid ∧ p.plane.canCommitWebDoc = true ∧ p.lock = .locked d.principal ∧ p.partition = d.partition) ∧
    (∀ ppart, d.parentPartition = some ppart → d.partition = ppart)

def SiteIsolationNonCoResidency (s : KernelState) : Prop :=
  ∀ d1 ∈ s.committedDocs, ∀ d2 ∈ s.committedDocs, d1.pid = d2.pid → d1.principal = d2.principal

def VaultAccessAuditInv (s : KernelState) : Prop :=
  ∀ v ∈ s.vaultLogs, v.plane.canReadRawVault = true ∧ v.itemOwnerPartition.profileId = v.reqProfileId ∧ v.itemOwnerPartition.isIncognito = v.reqIncognito

def StoragePartitionAuditInv (s : KernelState) : Prop := ∀ st ∈ s.storageLogs, st.procPartition = st.targetPartition
def TrustedKeysMonotonic (s : KernelState) : Prop := ∀ k ∈ s.trustedKeyIds, k ∈ s.initialTrustedKeys

def CamelNonExfiltrationInv (s : KernelState) : Prop :=
  ∀ e ∈ s.egressLogs, e.taint.integrity.isUntrusted = false ∧
    (e.taint.confidentiality.isConfidential = true →
      ∃ nonce keyId, e.hitlNonce = some nonce ∧ e.hitlKeyId = some keyId ∧ nonce ∈ s.consumedNonces ∧ keyId ∈ s.initialTrustedKeys)

def HitlWriteAuditInv (s : KernelState) : Prop :=
  (∀ w ∈ s.writeLogs, w.sourcePlane.canPerformPrivilegedMutation = true ∧ w.sourceTaint.integrity.isUntrusted = false ∧
    (w.actionKind = .autofillVault → w.sourcePlane.canReadRawVault = true ∧ w.topLevelOriginVerified = true) ∧
    w.keyId ∈ s.initialTrustedKeys ∧ w.nonce ∈ s.consumedNonces ∧ w.actionKind ≠ .egress) ∧ s.consumedNonces.Nodup

def BrowserSafetyInvariant (s : KernelState) : Prop :=
  UniquePids s ∧ DocsRespectProcessLock s ∧ SiteIsolationNonCoResidency s ∧ VaultAccessAuditInv s ∧
  StoragePartitionAuditInv s ∧ TrustedKeysMonotonic s ∧ CamelNonExfiltrationInv s ∧ HitlWriteAuditInv s

/-! ## Vura v5.0 Arch 4S 3-Plane Security Kernel & Machine-Checked Proofs (`VRA5-KRN-01`) -/

namespace V5

inductive ExecPlaneV5 where
  | planeAKernel | planeAKernelTask | planeAVuraInternalPage | planeAVrbThirdPartyApp
  | planeASandboxedEmailWorker | planeCVuraEngineHost | planeCVuraPageWorker
  | planeBCefHost | planeBCefRenderer | planeBMv3Extension
  deriving DecidableEq, Repr

def ExecPlaneV5.isPlaneA : ExecPlaneV5 → Bool
  | .planeAKernel => true | .planeAKernelTask => true | .planeAVuraInternalPage => true
  | .planeAVrbThirdPartyApp => true | .planeASandboxedEmailWorker => true | _ => false

def ExecPlaneV5.isPlaneC : ExecPlaneV5 → Bool
  | .planeCVuraEngineHost => true | .planeCVuraPageWorker => true | _ => false

def ExecPlaneV5.isPlaneB : ExecPlaneV5 → Bool
  | .planeBCefHost => true | .planeBCefRenderer => true | .planeBMv3Extension => true | _ => false

def ExecPlaneV5.requiresArch4sWx (p : ExecPlaneV5) : Bool := p.isPlaneA || p.isPlaneC

def ExecPlaneV5.canReadRawVault : ExecPlaneV5 → Bool
  | .planeAKernel => true | .planeAKernelTask => true | _ => false

def ExecPlaneV5.canPerformPrivilegedMutation : ExecPlaneV5 → Bool
  | .planeAKernel => true | .planeAKernelTask => true | .planeAVuraInternalPage => true | _ => false

inductive UrlSchemeV5 where
  | vuraInternal | vrbPackage | httpsWeb | httpWeb | blobUrl | dataUrl | aboutBlank
  deriving DecidableEq, Repr

def UrlSchemeV5.isWebContent : UrlSchemeV5 → Bool
  | .httpsWeb => true | .httpWeb => true | .blobUrl => true | .dataUrl => true | .aboutBlank => true | _ => false

def ExecPlaneV5.canHostScheme (plane : ExecPlaneV5) (scheme : UrlSchemeV5) : Bool :=
  match plane, scheme with
  | .planeAVuraInternalPage, .vuraInternal => true
  | .planeAVrbThirdPartyApp, .vrbPackage => true
  | .planeCVuraPageWorker, s => s.isWebContent
  | .planeBCefRenderer, s => s.isWebContent
  | .planeBMv3Extension, s => s.isWebContent
  | _, _ => false

def defaultTaintForPlaneV5 : ExecPlaneV5 → Label
  | .planeAKernel => { integrity := .trustedUser, confidentiality := .publicData }
  | .planeAKernelTask => { integrity := .trustedUser, confidentiality := .publicData }
  | .planeAVuraInternalPage => { integrity := .trustedUser, confidentiality := .workspaceInternal }
  | .planeASandboxedEmailWorker => { integrity := .untrustedMail, confidentiality := .sensitiveMail }
  | .planeCVuraEngineHost => { integrity := .trustedUser, confidentiality := .publicData }
  | _ => { integrity := .untrustedWeb, confidentiality := .publicData }

structure HardwareWxPolicyV5 where
  allowJit : Bool
  acgEnabled : Bool
  denyPtraceAttach : Bool
  rwxMapJitPages : Nat
  jsNanBoxing64Bit : Bool
  jsValueBytes64Bit : Nat
  libcefLoadedInProcess : Bool
  deriving DecidableEq, Repr

def HardwareWxPolicyV5.satisfiesArch4sWx (w : HardwareWxPolicyV5) : Bool :=
  (!w.allowJit) && w.acgEnabled && w.denyPtraceAttach && (w.rwxMapJitPages == 0) &&
  (!w.jsNanBoxing64Bit) && (w.jsValueBytes64Bit == 16) && (!w.libcefLoadedInProcess)

def arch4sDefaultWx : HardwareWxPolicyV5 :=
  { allowJit := false, acgEnabled := true, denyPtraceAttach := true, rwxMapJitPages := 0
  , jsNanBoxing64Bit := false, jsValueBytes64Bit := 16, libcefLoadedInProcess := false }

def wxValidForPlane (plane : ExecPlaneV5) (w : HardwareWxPolicyV5) : Bool :=
  if plane.requiresArch4sWx then w.satisfiesArch4sWx
  else if plane == .planeBCefHost then (!w.allowJit) && (w.rwxMapJitPages == 0)
  else true

structure SitePrincipalV5 where
  scheme : UrlSchemeV5
  siteId : Nat
  coopGroupId : Nat
  signedFirstPartyManifest : Bool
  deriving DecidableEq, Repr

inductive ProcessLockV5 where | unlocked | locked (principal : SitePrincipalV5) deriving DecidableEq, Repr

structure ProcessRecordV5 where
  pid : Nat
  plane : ExecPlaneV5
  lock : ProcessLockV5
  partition : PartitionKey
  taint : Label
  wxPolicy : HardwareWxPolicyV5
  deriving DecidableEq, Repr

structure PendingNavV5 where
  navId : Nat
  initiatorScheme : UrlSchemeV5
  initiatorTrustedChrome : Bool
  targetPrincipal : SitePrincipalV5
  targetPartition : PartitionKey
  contentLabel : Label
  corbOrbAllowed : Bool
  browserValidated : Bool
  deriving DecidableEq, Repr

def validSchemeInitiation (nav : PendingNavV5) : Bool :=
  match nav.targetPrincipal.scheme with
  | .vuraInternal => nav.targetPrincipal.signedFirstPartyManifest &&
      (nav.initiatorTrustedChrome || (nav.initiatorScheme == .vuraInternal)) && (!nav.contentLabel.integrity.isUntrusted)
  | _ => true

def validSchemeRedirect (oldScheme newScheme : UrlSchemeV5) (newSigned : Bool) (newLabel : Label) : Bool :=
  match oldScheme, newScheme with
  | .vuraInternal, .vuraInternal => newSigned && (!newLabel.integrity.isUntrusted)
  | .vrbPackage, .vrbPackage => true
  | o, n => o.isWebContent && n.isWebContent

def validOopifSchemePair (parentScheme childScheme : UrlSchemeV5) : Bool :=
  match parentScheme, childScheme with
  | .vuraInternal, .vuraInternal => true
  | .vrbPackage, .vrbPackage => true
  | p, c => p.isWebContent && c.isWebContent

structure CommittedDocV5 where
  pid : Nat
  plane : ExecPlaneV5
  principal : SitePrincipalV5
  partition : PartitionKey
  parentPartition : Option PartitionKey
  parentScheme : Option UrlSchemeV5
  deriving DecidableEq, Repr

structure VaultAccessLogV5 where
  pid : Nat
  plane : ExecPlaneV5
  itemId : Nat
  reqProfileId : Nat
  reqIncognito : Bool
  itemOwnerPartition : PartitionKey
  deriving DecidableEq, Repr

structure WriteLogV5 where
  sourcePid : Nat
  sourcePlane : ExecPlaneV5
  sourcePartition : PartitionKey
  targetProfileId : Nat
  targetIncognito : Bool
  topLevelOriginVerified : Bool
  sourceTaint : Label
  actionKind : HitlActionKind
  payloadHash : Nat
  destSiteId : Nat
  nonce : Nat
  keyId : Nat
  deriving DecidableEq, Repr

structure MemoryMapLogV5 where
  pid : Nat
  plane : ExecPlaneV5
  partition : PartitionKey
  pageCount : Nat
  writeable : Bool
  executable : Bool
  isMapJit : Bool
  deriving DecidableEq, Repr

structure SopWatermarkResetLogV5 where
  pid : Nat
  plane : ExecPlaneV5
  partition : PartitionKey
  prototypeDirty : Bool
  crossOriginBoundary : Bool
  swappedPristineSnapshot : Bool
  deriving DecidableEq, Repr

structure KernelStateV5 where
  processes : List ProcessRecordV5
  allocatedPids : List Nat
  pendingNavs : List PendingNavV5
  committedDocs : List CommittedDocV5
  vaultItems : List VaultItem
  initialTrustedKeys : List Nat
  trustedKeyIds : List Nat
  consumedNonces : List Nat
  vaultLogs : List VaultAccessLogV5
  storageLogs : List StorageAccessLog
  egressLogs : List EgressLog
  writeLogs : List WriteLogV5
  memoryMapLogs : List MemoryMapLogV5
  sopResetLogs : List SopWatermarkResetLogV5
  deriving DecidableEq, Repr

def KernelStateV5.init (kernelProfileId : Nat) (trustedKeys : List Nat) (vault : List VaultItem) : KernelStateV5 :=
  { processes := [ { pid := 0, plane := .planeAKernel, lock := .unlocked
                   , partition := { profileId := kernelProfileId, isIncognito := false, workspaceId := 0, topLevelSiteId := 0 }
                   , taint := defaultTaintForPlaneV5 .planeAKernel, wxPolicy := arch4sDefaultWx } ]
  , allocatedPids := [0], pendingNavs := [], committedDocs := [], vaultItems := vault
  , initialTrustedKeys := trustedKeys, trustedKeyIds := trustedKeys, consumedNonces := []
  , vaultLogs := [], storageLogs := [], egressLogs := [], writeLogs := [], memoryMapLogs := [], sopResetLogs := [] }

def findProcessV5 (ps : List ProcessRecordV5) (pid : Nat) : Option ProcessRecordV5 := ps.find? (fun p => p.pid == pid)
def findPendingNavV5 (ns : List PendingNavV5) (navId : Nat) : Option PendingNavV5 := ns.find? (fun n => n.navId == navId)
def findDocByPidV5 (ds : List CommittedDocV5) (pid : Nat) : Option CommittedDocV5 := ds.find? (fun d => d.pid == pid)

def hasActiveTopLevelDocForSiteV5 (ds : List CommittedDocV5) (destSiteId targetProfileId : Nat) (targetIncognito : Bool) : Bool :=
  ds.any (fun d => d.parentPartition.isNone && (d.principal.scheme != .vrbPackage) &&
    (d.principal.siteId == destSiteId) && (d.partition.profileId == targetProfileId) && (d.partition.isIncognito == targetIncognito))

def lockOneV5 (pid : Nat) (principal : SitePrincipalV5) (p : ProcessRecordV5) : ProcessRecordV5 :=
  if p.pid == pid then
    match p.lock with | .unlocked => { p with lock := .locked principal } | .locked existing => { p with lock := .locked existing }
  else p

def setProcessLockV5 (ps : List ProcessRecordV5) (pid : Nat) (principal : SitePrincipalV5) : List ProcessRecordV5 := ps.map (lockOneV5 pid principal)
def taintOneV5 (pid : Nat) (added : Label) (p : ProcessRecordV5) : ProcessRecordV5 :=
  if p.pid == pid then { p with taint := p.taint.join added } else p
def joinProcessTaintV5 (ps : List ProcessRecordV5) (pid : Nat) (added : Label) : List ProcessRecordV5 := ps.map (taintOneV5 pid added)
def removePendingNavV5 (ns : List PendingNavV5) (navId : Nat) : List PendingNavV5 := ns.filter (fun n => n.navId != navId)

def validHitlForV5 (s : KernelStateV5) (kind : HitlActionKind) (payloadHash destSiteId : Nat) (r : HitlReceipt) : Bool :=
  r.sigVerified && (r.actionKind == kind) && (r.payloadHash == payloadHash) &&
  (r.destSiteId == destSiteId) && s.trustedKeyIds.contains r.keyId && !(s.consumedNonces.contains r.nonce)

inductive KernelOpV5 where
  | spawnProcess (pid : Nat) (plane : ExecPlaneV5) (partition : PartitionKey) (wxPolicy : HardwareWxPolicyV5)
  | terminateProcess (pid : Nat)
  | lockProcess (pid : Nat) (principal : SitePrincipalV5)
  | registerPendingNav (nav : PendingNavV5)
  | redirectPendingNav (navId : Nat) (newPrincipal : SitePrincipalV5) (newPartition : PartitionKey)
      (newLabel : Label) (newCorbAllowed : Bool) (browserValidated : Bool)
  | commitNav (pid : Nat) (navId : Nat)
  | commitSubframeOopif (parentPid : Nat) (childPid : Nat) (navId : Nat)
  | readStorage (pid : Nat) (targetPartition : PartitionKey) (dataLabel : Label)
  | readVault (pid : Nat) (itemId : Nat) (reqProfileId : Nat) (reqIncognito : Bool)
  | emitEgress (pid : Nat) (payloadHash : Nat) (destSiteId : Nat)
      (reqProfileId : Nat) (reqIncognito : Bool) (receipt : Option HitlReceipt)
  | performMutation (pid : Nat) (actionKind : HitlActionKind) (payloadHash : Nat) (destSiteId : Nat)
      (targetProfileId : Nat) (targetIncognito : Bool) (receipt : HitlReceipt)
  | mapMemoryPages (pid : Nat) (pageCount : Nat) (writeable : Bool) (executable : Bool) (isMapJit : Bool)
  | resetJsGlobalWatermark (pid : Nat) (prototypeDirty : Bool) (crossOriginBoundary : Bool) (swappedPristineSnapshot : Bool)
  | revokeKey (keyId : Nat)
  | purgeIncognitoPartition (profileId : Nat)
  deriving DecidableEq, Repr

structure StepOutV5 where
  decision : OpDecision
  state : KernelStateV5
  deriving DecidableEq, Repr

def kernelStepV5 (s : KernelStateV5) (op : KernelOpV5) : StepOutV5 :=
  match op with
  | .spawnProcess pid plane partition wxPolicy =>
    if s.allocatedPids.contains pid || (plane == .planeAKernel) || !(wxValidForPlane plane wxPolicy) then
      { decision := .rejected, state := s }
    else
      let newProc : ProcessRecordV5 := { pid := pid, plane := plane, lock := .unlocked, partition := partition, taint := defaultTaintForPlaneV5 plane, wxPolicy := wxPolicy }
      { decision := .allowed, state := { s with processes := newProc :: s.processes, allocatedPids := pid :: s.allocatedPids } }
  | .terminateProcess pid =>
    match findProcessV5 s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if proc.plane == .planeAKernel then { decision := .rejected, state := s }
      else { decision := .allowed, state := { s with processes := s.processes.filter (fun p => p.pid != pid), committedDocs := s.committedDocs.filter (fun d => d.pid != pid) } }
  | .lockProcess pid principal =>
    match findProcessV5 s.processes pid with
    | none => { decision := .rejected, state := s }
    | some p =>
      if !(p.plane.canHostScheme principal.scheme) || ((principal.scheme == .vuraInternal) && !principal.signedFirstPartyManifest) then
        { decision := .rejected, state := s }
      else match p.lock with
        | .unlocked => { decision := .allowed, state := { s with processes := setProcessLockV5 s.processes pid principal } }
        | .locked existing => if existing == principal then { decision := .allowed, state := s } else { decision := .rejected, state := s }
  | .registerPendingNav nav =>
    if !nav.browserValidated || !(validSchemeInitiation nav) || (findPendingNavV5 s.pendingNavs nav.navId).isSome then
      { decision := .rejected, state := s }
    else { decision := .allowed, state := { s with pendingNavs := nav :: s.pendingNavs } }
  | .redirectPendingNav navId newPrincipal newPartition newLabel newCorbAllowed browserValidated =>
    match findPendingNavV5 s.pendingNavs navId with
    | none => { decision := .rejected, state := s }
    | some oldNav =>
      let sameContainer : Bool := (newPartition.profileId == oldNav.targetPartition.profileId) &&
        (newPartition.isIncognito == oldNav.targetPartition.isIncognito) && (newPartition.workspaceId == oldNav.targetPartition.workspaceId)
      let schemeOk : Bool := validSchemeRedirect oldNav.targetPrincipal.scheme newPrincipal.scheme newPrincipal.signedFirstPartyManifest newLabel
      if !browserValidated || !sameContainer || !schemeOk then
        { decision := .rejected, state := { s with pendingNavs := removePendingNavV5 s.pendingNavs navId } }
      else
        let updated : PendingNavV5 := { navId := navId, initiatorScheme := oldNav.initiatorScheme, initiatorTrustedChrome := oldNav.initiatorTrustedChrome, targetPrincipal := newPrincipal, targetPartition := newPartition, contentLabel := newLabel, corbOrbAllowed := newCorbAllowed, browserValidated := true }
        { decision := .allowed, state := { s with pendingNavs := updated :: removePendingNavV5 s.pendingNavs navId } }
  | .commitNav pid navId =>
    match findProcessV5 s.processes pid, findPendingNavV5 s.pendingNavs navId with
    | some proc, some nav =>
      if !(proc.plane.canHostScheme nav.targetPrincipal.scheme) ||
         ((nav.targetPrincipal.scheme == .vuraInternal) && !nav.targetPrincipal.signedFirstPartyManifest) ||
         !nav.browserValidated || !nav.corbOrbAllowed then { decision := .rejected, state := s }
      else if proc.partition != nav.targetPartition then { decision := .rejected, state := s }
      else match proc.lock with
        | .locked lockedPrincipal =>
          if lockedPrincipal == nav.targetPrincipal then
            let doc : CommittedDocV5 := { pid := pid, plane := proc.plane, principal := nav.targetPrincipal, partition := nav.targetPartition, parentPartition := none, parentScheme := none }
            { decision := .allowed, state := { s with processes := joinProcessTaintV5 s.processes pid nav.contentLabel, pendingNavs := removePendingNavV5 s.pendingNavs navId, committedDocs := doc :: s.committedDocs } }
          else { decision := .rejected, state := s }
        | .unlocked => { decision := .rejected, state := s }
    | _, _ => { decision := .rejected, state := s }
  | .commitSubframeOopif parentPid childPid navId =>
    match findDocByPidV5 s.committedDocs parentPid, findProcessV5 s.processes childPid, findPendingNavV5 s.pendingNavs navId with
    | some parentDoc, some childProc, some nav =>
      if !(childProc.plane.canHostScheme nav.targetPrincipal.scheme) ||
         ((nav.targetPrincipal.scheme == .vuraInternal) && !nav.targetPrincipal.signedFirstPartyManifest) ||
         !(validOopifSchemePair parentDoc.principal.scheme nav.targetPrincipal.scheme) ||
         !nav.browserValidated || !nav.corbOrbAllowed then { decision := .rejected, state := s }
      else if nav.targetPartition != parentDoc.partition then { decision := .rejected, state := s }
      else if childProc.partition != nav.targetPartition then { decision := .rejected, state := s }
      else match childProc.lock with
        | .locked lockedPrincipal =>
          if lockedPrincipal == nav.targetPrincipal then
            let doc : CommittedDocV5 := { pid := childPid, plane := childProc.plane, principal := nav.targetPrincipal, partition := nav.targetPartition, parentPartition := some parentDoc.partition, parentScheme := some parentDoc.principal.scheme }
            { decision := .allowed, state := { s with processes := joinProcessTaintV5 s.processes childPid nav.contentLabel, pendingNavs := removePendingNavV5 s.pendingNavs navId, committedDocs := doc :: s.committedDocs } }
          else { decision := .rejected, state := s }
        | .unlocked => { decision := .rejected, state := s }
    | _, _, _ => { decision := .rejected, state := s }
  | .readStorage pid targetPartition dataLabel =>
    match findProcessV5 s.processes pid with
    | some proc =>
      if proc.plane.canReadRawVault && dataLabel.integrity.isUntrusted then { decision := .rejected, state := s }
      else if proc.partition == targetPartition then
        let log : StorageAccessLog := { pid := pid, procPartition := proc.partition, targetPartition := targetPartition }
        { decision := .allowed, state := { s with processes := joinProcessTaintV5 s.processes pid dataLabel, storageLogs := log :: s.storageLogs } }
      else { decision := .rejected, state := s }
    | none => { decision := .rejected, state := s }
  | .readVault pid itemId reqProfileId reqIncognito =>
    match findProcessV5 s.processes pid, findVaultItem s.vaultItems itemId with
    | some proc, some item =>
      if !proc.plane.canReadRawVault then { decision := .rejected, state := s }
      else if (item.ownerPartition.profileId != reqProfileId) || (item.ownerPartition.isIncognito != reqIncognito) then { decision := .rejected, state := s }
      else if (proc.plane == .planeAKernelTask) && ((proc.partition.profileId != reqProfileId) || (proc.partition.isIncognito != reqIncognito)) then { decision := .rejected, state := s }
      else
        let vaultLabel : Label := { integrity := .trustedUser, confidentiality := item.confidentiality }
        let log : VaultAccessLogV5 := { pid := pid, plane := proc.plane, itemId := itemId, reqProfileId := reqProfileId, reqIncognito := reqIncognito, itemOwnerPartition := item.ownerPartition }
        { decision := .allowed, state := { s with processes := joinProcessTaintV5 s.processes pid vaultLabel, vaultLogs := log :: s.vaultLogs } }
    | _, _ => { decision := .rejected, state := s }
  | .emitEgress pid payloadHash destSiteId reqProfileId reqIncognito mReceipt =>
    match findProcessV5 s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if proc.taint.integrity.isUntrusted then { decision := .rejected, state := s }
      else if (!proc.plane.canReadRawVault) && ((proc.partition.profileId != reqProfileId) || (proc.partition.isIncognito != reqIncognito)) then { decision := .rejected, state := s }
      else if proc.taint.confidentiality.isConfidential then
        match mReceipt with
        | none => { decision := .rejected, state := s }
        | some r =>
          if validHitlForV5 s .egress payloadHash destSiteId r then
            let ev : EgressLog := { sourcePid := pid, sourcePartition := proc.partition, reqProfileId := reqProfileId, reqIncognito := reqIncognito, taint := proc.taint, payloadHash := payloadHash, destSiteId := destSiteId, hitlNonce := some r.nonce, hitlKeyId := some r.keyId }
            { decision := .allowed, state := { s with consumedNonces := r.nonce :: s.consumedNonces, egressLogs := ev :: s.egressLogs } }
          else { decision := .rejected, state := s }
      else
        let ev : EgressLog := { sourcePid := pid, sourcePartition := proc.partition, reqProfileId := reqProfileId, reqIncognito := reqIncognito, taint := proc.taint, payloadHash := payloadHash, destSiteId := destSiteId, hitlNonce := none, hitlKeyId := none }
        { decision := .allowed, state := { s with egressLogs := ev :: s.egressLogs } }
  | .performMutation pid actionKind payloadHash destSiteId targetProfileId targetIncognito receipt =>
    match findProcessV5 s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if actionKind == .egress then { decision := .rejected, state := s }
      else if !proc.plane.canPerformPrivilegedMutation || proc.taint.integrity.isUntrusted then { decision := .rejected, state := s }
      else if (actionKind == .autofillVault) && !proc.plane.canReadRawVault then { decision := .rejected, state := s }
      else if (!proc.plane.canReadRawVault) && ((proc.partition.profileId != targetProfileId) || (proc.partition.isIncognito != targetIncognito)) then { decision := .rejected, state := s }
      else
        let topDocOk : Bool := hasActiveTopLevelDocForSiteV5 s.committedDocs destSiteId targetProfileId targetIncognito
        if (actionKind == .autofillVault) && !topDocOk then { decision := .rejected, state := s }
        else if validHitlForV5 s actionKind payloadHash destSiteId receipt then
          let w : WriteLogV5 := { sourcePid := pid, sourcePlane := proc.plane, sourcePartition := proc.partition, targetProfileId := targetProfileId, targetIncognito := targetIncognito, topLevelOriginVerified := topDocOk, sourceTaint := proc.taint, actionKind := actionKind, payloadHash := payloadHash, destSiteId := destSiteId, nonce := receipt.nonce, keyId := receipt.keyId }
          { decision := .allowed, state := { s with consumedNonces := receipt.nonce :: s.consumedNonces, writeLogs := w :: s.writeLogs } }
        else { decision := .rejected, state := s }
  | .mapMemoryPages pid pageCount writeable executable isMapJit =>
    match findProcessV5 s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if pageCount == 0 then { decision := .rejected, state := s }
      else if (proc.plane.requiresArch4sWx || (proc.plane == .planeBCefHost)) && ((writeable && executable) || isMapJit) then
        { decision := .rejected, state := s }
      else
        let m : MemoryMapLogV5 := { pid := pid, plane := proc.plane, partition := proc.partition, pageCount := pageCount, writeable := writeable, executable := executable, isMapJit := isMapJit }
        { decision := .allowed, state := { s with memoryMapLogs := m :: s.memoryMapLogs } }
  | .resetJsGlobalWatermark pid prototypeDirty crossOriginBoundary swappedPristineSnapshot =>
    match findProcessV5 s.processes pid with
    | none => { decision := .rejected, state := s }
    | some proc =>
      if proc.plane != .planeCVuraPageWorker then { decision := .rejected, state := s }
      else if (prototypeDirty || crossOriginBoundary) && !swappedPristineSnapshot then { decision := .rejected, state := s }
      else
        let rlog : SopWatermarkResetLogV5 := { pid := pid, plane := proc.plane, partition := proc.partition, prototypeDirty := prototypeDirty, crossOriginBoundary := crossOriginBoundary, swappedPristineSnapshot := swappedPristineSnapshot }
        { decision := .allowed, state := { s with sopResetLogs := rlog :: s.sopResetLogs } }
  | .revokeKey keyId =>
    { decision := .allowed, state := { s with trustedKeyIds := s.trustedKeyIds.filter (fun k => k != keyId) } }
  | .purgeIncognitoPartition profileId =>
    { decision := .allowed
    , state := { s with
        processes := s.processes.filter (fun p => !isTargetIncognito profileId p.partition)
      , pendingNavs := s.pendingNavs.filter (fun n => !isTargetIncognito profileId n.targetPartition)
      , committedDocs := s.committedDocs.filter (fun d => !isTargetIncognito profileId d.partition)
      , vaultItems := s.vaultItems.filter (fun v => !isTargetIncognito profileId v.ownerPartition)
      , vaultLogs := s.vaultLogs.filter (fun vl => !(isTargetIncognito profileId vl.itemOwnerPartition || isTargetIncognitoPair profileId vl.reqProfileId vl.reqIncognito))
      , storageLogs := s.storageLogs.filter (fun sl => !isTargetIncognito profileId sl.targetPartition)
      , egressLogs := s.egressLogs.filter (fun el => !(isTargetIncognito profileId el.sourcePartition || isTargetIncognitoPair profileId el.reqProfileId el.reqIncognito))
      , writeLogs := s.writeLogs.filter (fun wl => !(isTargetIncognito profileId wl.sourcePartition || isTargetIncognitoPair profileId wl.targetProfileId wl.targetIncognito))
      , memoryMapLogs := s.memoryMapLogs.filter (fun ml => !isTargetIncognito profileId ml.partition)
      , sopResetLogs := s.sopResetLogs.filter (fun sl => !isTargetIncognito profileId sl.partition) } }

def runTraceV5 (s : KernelStateV5) : List KernelOpV5 → KernelStateV5
  | [] => s | op :: rest => runTraceV5 (kernelStepV5 s op).state rest

def UniquePidsV5 (s : KernelStateV5) : Prop :=
  (∀ p1 ∈ s.processes, ∀ p2 ∈ s.processes, p1.pid = p2.pid → p1 = p2) ∧
  (∀ p ∈ s.processes, p.pid ∈ s.allocatedPids) ∧
  (∃ pk ∈ s.processes, pk.pid = 0 ∧ pk.plane = .planeAKernel ∧ pk.partition.isIncognito = false ∧ pk.wxPolicy.satisfiesArch4sWx = true)

def DocsRespectProcessLockV5 (s : KernelStateV5) : Prop :=
  ∀ d ∈ s.committedDocs,
    (∃ p ∈ s.processes, p.pid = d.pid ∧ p.plane = d.plane ∧ p.plane.canHostScheme d.principal.scheme = true ∧ p.lock = .locked d.principal ∧ p.partition = d.partition) ∧
    (d.principal.scheme = .vuraInternal → d.principal.signedFirstPartyManifest = true) ∧
    (∀ ppart, d.parentPartition = some ppart → d.partition = ppart) ∧
    (∀ psch, d.parentScheme = some psch → validOopifSchemePair psch d.principal.scheme = true)

def SiteIsolationNonCoResidencyV5 (s : KernelStateV5) : Prop :=
  ∀ d1 ∈ s.committedDocs, ∀ d2 ∈ s.committedDocs, d1.pid = d2.pid → d1.principal = d2.principal

def VuraVrbSchemeIsolationInv (s : KernelStateV5) : Prop :=
  ∀ d ∈ s.committedDocs,
    (d.principal.scheme = .vuraInternal → d.plane = .planeAVuraInternalPage ∧ d.principal.signedFirstPartyManifest = true ∧ d.parentScheme ≠ some .vrbPackage) ∧
    (d.principal.scheme = .vrbPackage → d.plane = .planeAVrbThirdPartyApp ∧ d.plane.canReadRawVault = false ∧ d.plane.canPerformPrivilegedMutation = false ∧ d.parentScheme ≠ some .vuraInternal)

def DualPlaneArch4sWxInv (s : KernelStateV5) : Prop :=
  (∀ p ∈ s.processes, (p.plane.isPlaneA = true ∨ p.plane.isPlaneC = true) →
    p.wxPolicy.allowJit = false ∧ p.wxPolicy.acgEnabled = true ∧ p.wxPolicy.denyPtraceAttach = true ∧
    p.wxPolicy.rwxMapJitPages = 0 ∧ p.wxPolicy.jsNanBoxing64Bit = false ∧ p.wxPolicy.jsValueBytes64Bit = 16 ∧
    p.wxPolicy.libcefLoadedInProcess = false) ∧
  (∀ m ∈ s.memoryMapLogs, (m.plane.isPlaneA = true ∨ m.plane.isPlaneC = true) →
    (m.writeable && m.executable) = false ∧ m.isMapJit = false)

def PlaneCSopWatermarkInv (s : KernelStateV5) : Prop :=
  ∀ r ∈ s.sopResetLogs, r.plane = .planeCVuraPageWorker ∧ ((r.prototypeDirty = true ∨ r.crossOriginBoundary = true) → r.swappedPristineSnapshot = true)

def VaultAccessAuditInvV5 (s : KernelStateV5) : Prop :=
  ∀ v ∈ s.vaultLogs, v.plane.canReadRawVault = true ∧ v.itemOwnerPartition.profileId = v.reqProfileId ∧ v.itemOwnerPartition.isIncognito = v.reqIncognito

def StoragePartitionAuditInvV5 (s : KernelStateV5) : Prop := ∀ st ∈ s.storageLogs, st.procPartition = st.targetPartition
def TrustedKeysMonotonicV5 (s : KernelStateV5) : Prop := ∀ k ∈ s.trustedKeyIds, k ∈ s.initialTrustedKeys

def CamelNonExfiltrationInvV5 (s : KernelStateV5) : Prop :=
  ∀ e ∈ s.egressLogs, e.taint.integrity.isUntrusted = false ∧
    (e.taint.confidentiality.isConfidential = true →
      ∃ nonce keyId, e.hitlNonce = some nonce ∧ e.hitlKeyId = some keyId ∧ nonce ∈ s.consumedNonces ∧ keyId ∈ s.initialTrustedKeys)

def HitlWriteAuditInvV5 (s : KernelStateV5) : Prop :=
  (∀ w ∈ s.writeLogs, w.sourcePlane.canPerformPrivilegedMutation = true ∧ w.sourceTaint.integrity.isUntrusted = false ∧
    (w.actionKind = .autofillVault → w.sourcePlane.canReadRawVault = true ∧ w.topLevelOriginVerified = true) ∧
    w.keyId ∈ s.initialTrustedKeys ∧ w.nonce ∈ s.consumedNonces ∧ w.actionKind ≠ .egress) ∧ s.consumedNonces.Nodup

def VuraV5SafetyInvariant (s : KernelStateV5) : Prop :=
  UniquePidsV5 s ∧ DocsRespectProcessLockV5 s ∧ SiteIsolationNonCoResidencyV5 s ∧ VuraVrbSchemeIsolationInv s ∧
  DualPlaneArch4sWxInv s ∧ PlaneCSopWatermarkInv s ∧ VaultAccessAuditInvV5 s ∧ StoragePartitionAuditInvV5 s ∧
  TrustedKeysMonotonicV5 s ∧ CamelNonExfiltrationInvV5 s ∧ HitlWriteAuditInvV5 s

private theorem mem_of_find?_some_v5 {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x rest ih =>
    simp [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; simp at h; subst h; exact ⟨List.Mem.head _, hpx⟩
    | false => rw [hpx] at h; have ⟨hmem, hp⟩ := ih h; exact ⟨List.Mem.tail _ hmem, hp⟩

private theorem requiresArch4sWx_of_plane_a_or_c (pl : ExecPlaneV5) (h : pl.isPlaneA = true ∨ pl.isPlaneC = true) :
    pl.requiresArch4sWx = true := by
  unfold ExecPlaneV5.requiresArch4sWx; rcases h with ha | hc
  · simp [ha]
  · simp [hc]

private theorem satisfiesArch4sWx_props (w : HardwareWxPolicyV5) (h : w.satisfiesArch4sWx = true) :
    w.allowJit = false ∧ w.acgEnabled = true ∧ w.denyPtraceAttach = true ∧ w.rwxMapJitPages = 0 ∧
    w.jsNanBoxing64Bit = false ∧ w.jsValueBytes64Bit = 16 ∧ w.libcefLoadedInProcess = false := by
  unfold HardwareWxPolicyV5.satisfiesArch4sWx at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem canHostScheme_vura_eq (pl : ExecPlaneV5) (h : pl.canHostScheme .vuraInternal = true) :
    pl = .planeAVuraInternalPage := by cases pl <;> simp [ExecPlaneV5.canHostScheme, UrlSchemeV5.isWebContent] at h ⊢

private theorem canHostScheme_vrb_eq (pl : ExecPlaneV5) (h : pl.canHostScheme .vrbPackage = true) :
    pl = .planeAVrbThirdPartyApp := by cases pl <;> simp [ExecPlaneV5.canHostScheme, UrlSchemeV5.isWebContent] at h ⊢

private theorem lockOneV5_preserves_meta (pid : Nat) (pr : SitePrincipalV5) (p : ProcessRecordV5) :
    (lockOneV5 pid pr p).pid = p.pid ∧ (lockOneV5 pid pr p).plane = p.plane ∧
    (lockOneV5 pid pr p).partition = p.partition ∧ (lockOneV5 pid pr p).wxPolicy = p.wxPolicy := by
  unfold lockOneV5; split
  · cases p.lock <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

private theorem lockOneV5_of_locked (pid : Nat) (pr : SitePrincipalV5) (p : ProcessRecordV5)
    (lockedP : SitePrincipalV5) (hlock : p.lock = .locked lockedP) : lockOneV5 pid pr p = p := by
  cases p with | mk _ _ plock _ _ _ => simp at hlock; subst hlock; unfold lockOneV5; split <;> rfl

private theorem setProcessLockV5_mem_locked (ps : List ProcessRecordV5) (pid : Nat) (pr : SitePrincipalV5)
    {p : ProcessRecordV5} (hp : p ∈ ps) {lockedP : SitePrincipalV5} (hlock : p.lock = .locked lockedP) :
    p ∈ setProcessLockV5 ps pid pr := by
  unfold setProcessLockV5; rw [List.mem_map]; exact ⟨p, hp, lockOneV5_of_locked pid pr p lockedP hlock⟩

private theorem taintOneV5_preserves_meta (pid : Nat) (added : Label) (p : ProcessRecordV5) :
    (taintOneV5 pid added p).pid = p.pid ∧ (taintOneV5 pid added p).plane = p.plane ∧
    (taintOneV5 pid added p).lock = p.lock ∧ (taintOneV5 pid added p).partition = p.partition ∧
    (taintOneV5 pid added p).wxPolicy = p.wxPolicy := by
  unfold taintOneV5; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem joinTaintV5_exists_same_meta (ps : List ProcessRecordV5) (pid : Nat) (added : Label)
    {p : ProcessRecordV5} (hp : p ∈ ps) :
    ∃ q ∈ joinProcessTaintV5 ps pid added,
      q.pid = p.pid ∧ q.plane = p.plane ∧ q.lock = p.lock ∧ q.partition = p.partition ∧ q.wxPolicy = p.wxPolicy :=
  ⟨taintOneV5 pid added p, List.mem_map.mpr ⟨p, hp, rfl⟩, taintOneV5_preserves_meta pid added p⟩

private theorem uniquePidsV5_setProcessLock (s : KernelStateV5) (pid : Nat) (pr : SitePrincipalV5)
    (hu : UniquePidsV5 s) : UniquePidsV5 { s with processes := setProcessLockV5 s.processes pid pr } := by
  rcases hu with ⟨hu1, hu2, ⟨pk, hpk, hpk0, hpkPlane, hpkInc, hpkWx⟩⟩
  unfold UniquePidsV5 setProcessLockV5; refine ⟨?_, ?_, ?_⟩
  · intro q1 hq1 q2 hq2 hpid
    rw [List.mem_map] at hq1 hq2; rcases hq1 with ⟨p1, hp1, rfl⟩; rcases hq2 with ⟨p2, hp2, rfl⟩
    rw [(lockOneV5_preserves_meta pid pr p1).1, (lockOneV5_preserves_meta pid pr p2).1] at hpid
    have heq := hu1 p1 hp1 p2 hp2 hpid; subst heq; rfl
  · intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨p, hp, rfl⟩
    rw [(lockOneV5_preserves_meta pid pr p).1]; exact hu2 p hp
  · refine ⟨lockOneV5 pid pr pk, List.mem_map.mpr ⟨pk, hpk, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [(lockOneV5_preserves_meta pid pr pk).1, hpk0]
    · rw [(lockOneV5_preserves_meta pid pr pk).2.1, hpkPlane]
    · rw [(lockOneV5_preserves_meta pid pr pk).2.2.1, hpkInc]
    · rw [(lockOneV5_preserves_meta pid pr pk).2.2.2, hpkWx]

private theorem uniquePidsV5_joinTaint_raw (ps : List ProcessRecordV5) (alloc : List Nat) (pid : Nat) (added : Label)
    (hu : (∀ p1 ∈ ps, ∀ p2 ∈ ps, p1.pid = p2.pid → p1 = p2) ∧ (∀ p ∈ ps, p.pid ∈ alloc) ∧
          (∃ pk ∈ ps, pk.pid = 0 ∧ pk.plane = .planeAKernel ∧ pk.partition.isIncognito = false ∧ pk.wxPolicy.satisfiesArch4sWx = true)) :
    (∀ q1 ∈ joinProcessTaintV5 ps pid added, ∀ q2 ∈ joinProcessTaintV5 ps pid added, q1.pid = q2.pid → q1 = q2) ∧
    (∀ q ∈ joinProcessTaintV5 ps pid added, q.pid ∈ alloc) ∧
    (∃ pk ∈ joinProcessTaintV5 ps pid added, pk.pid = 0 ∧ pk.plane = .planeAKernel ∧ pk.partition.isIncognito = false ∧ pk.wxPolicy.satisfiesArch4sWx = true) := by
  rcases hu with ⟨hu1, hu2, ⟨pk, hpk, hpk0, hpkPlane, hpkInc, hpkWx⟩⟩
  unfold joinProcessTaintV5; refine ⟨?_, ?_, ?_⟩
  · intro q1 hq1 q2 hq2 hpid
    rw [List.mem_map] at hq1 hq2; rcases hq1 with ⟨p1, hp1, rfl⟩; rcases hq2 with ⟨p2, hp2, rfl⟩
    rw [(taintOneV5_preserves_meta pid added p1).1, (taintOneV5_preserves_meta pid added p2).1] at hpid
    have heq := hu1 p1 hp1 p2 hp2 hpid; subst heq; rfl
  · intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨p, hp, rfl⟩
    rw [(taintOneV5_preserves_meta pid added p).1]; exact hu2 p hp
  · refine ⟨taintOneV5 pid added pk, List.mem_map.mpr ⟨pk, hpk, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [(taintOneV5_preserves_meta pid added pk).1, hpk0]
    · rw [(taintOneV5_preserves_meta pid added pk).2.1, hpkPlane]
    · rw [(taintOneV5_preserves_meta pid added pk).2.2.2.1, hpkInc]
    · rw [(taintOneV5_preserves_meta pid added pk).2.2.2.2, hpkWx]

private theorem docs_preserved_on_joinTaint (s : KernelStateV5) (pid : Nat) (lbl : Label)
    (hdocs : DocsRespectProcessLockV5 s) (d : CommittedDocV5) (hd : d ∈ s.committedDocs) :
    (∃ q ∈ joinProcessTaintV5 s.processes pid lbl,
      q.pid = d.pid ∧ q.plane = d.plane ∧ q.plane.canHostScheme d.principal.scheme = true ∧
      q.lock = .locked d.principal ∧ q.partition = d.partition) ∧
    (d.principal.scheme = .vuraInternal → d.principal.signedFirstPartyManifest = true) ∧
    (∀ ppart, d.parentPartition = some ppart → d.partition = ppart) ∧
    (∀ psch, d.parentScheme = some psch → validOopifSchemePair psch d.principal.scheme = true) := by
  rcases hdocs d hd with ⟨⟨p, hp, hpid, hppl, hhost, hplock, hppart⟩, hsig, hpp, hps⟩
  rcases joinTaintV5_exists_same_meta s.processes pid lbl hp with ⟨q, hq, hqpid, hqpl, hqlock, hqpart, _⟩
  exact ⟨⟨q, hq, by rw [hqpid, hpid], by rw [hqpl, hppl], by rw [hqpl, hhost], by rw [hqlock, hplock], by rw [hqpart, hppart]⟩, hsig, hpp, hps⟩

private theorem site_isolation_of_unique_and_docs_v5 (s : KernelStateV5)
    (huniq : UniquePidsV5 s) (hdocs : DocsRespectProcessLockV5 s) : SiteIsolationNonCoResidencyV5 s := by
  intro d1 hd1 d2 hd2 hpidEq
  rcases (hdocs d1 hd1).1 with ⟨p1, hp1, hpid1, _, _, hlock1, _⟩
  rcases (hdocs d2 hd2).1 with ⟨p2, hp2, hpid2, _, _, hlock2, _⟩
  have heqP := huniq.1 p1 hp1 p2 hp2 (by rw [hpid1, hpid2, hpidEq])
  subst heqP; rw [hlock1] at hlock2; injection hlock2

private theorem scheme_isolation_of_docs_v5 (s : KernelStateV5) (hdocs : DocsRespectProcessLockV5 s) :
    VuraVrbSchemeIsolationInv s := by
  intro d hd
  rcases hdocs d hd with ⟨⟨_, _, _, hppl, hhost, _, _⟩, hsig, _, hoop⟩
  rw [hppl] at hhost; refine ⟨?_, ?_⟩
  · intro hvura; rw [hvura] at hhost
    refine ⟨canHostScheme_vura_eq d.plane hhost, hsig hvura, fun hpar => ?_⟩
    have hv := hoop .vrbPackage hpar; rw [hvura] at hv; simp [validOopifSchemePair, UrlSchemeV5.isWebContent] at hv
  · intro hvrb; rw [hvrb] at hhost; have hdpl := canHostScheme_vrb_eq d.plane hhost
    refine ⟨hdpl, by rw [hdpl]; rfl, by rw [hdpl]; rfl, fun hpar => ?_⟩
    have hv := hoop .vuraInternal hpar; rw [hvrb] at hv; simp [validOopifSchemePair, UrlSchemeV5.isWebContent] at hv

private theorem wx_inv_setProcessLock (ps : List ProcessRecordV5) (pid : Nat) (pr : SitePrincipalV5)
    (hwx : ∀ p ∈ ps, (p.plane.isPlaneA = true ∨ p.plane.isPlaneC = true) →
      p.wxPolicy.allowJit = false ∧ p.wxPolicy.acgEnabled = true ∧ p.wxPolicy.denyPtraceAttach = true ∧
      p.wxPolicy.rwxMapJitPages = 0 ∧ p.wxPolicy.jsNanBoxing64Bit = false ∧ p.wxPolicy.jsValueBytes64Bit = 16 ∧
      p.wxPolicy.libcefLoadedInProcess = false) :
    ∀ q ∈ setProcessLockV5 ps pid pr, (q.plane.isPlaneA = true ∨ q.plane.isPlaneC = true) →
      q.wxPolicy.allowJit = false ∧ q.wxPolicy.acgEnabled = true ∧ q.wxPolicy.denyPtraceAttach = true ∧
      q.wxPolicy.rwxMapJitPages = 0 ∧ q.wxPolicy.jsNanBoxing64Bit = false ∧ q.wxPolicy.jsValueBytes64Bit = 16 ∧
      q.wxPolicy.libcefLoadedInProcess = false := by
  intro q hq hpl; unfold setProcessLockV5 at hq; rw [List.mem_map] at hq; rcases hq with ⟨p, hp, rfl⟩
  have hm := lockOneV5_preserves_meta pid pr p; rw [hm.2.1] at hpl; rw [hm.2.2.2]; exact hwx p hp hpl

private theorem wx_inv_joinTaint (ps : List ProcessRecordV5) (pid : Nat) (added : Label)
    (hwx : ∀ p ∈ ps, (p.plane.isPlaneA = true ∨ p.plane.isPlaneC = true) →
      p.wxPolicy.allowJit = false ∧ p.wxPolicy.acgEnabled = true ∧ p.wxPolicy.denyPtraceAttach = true ∧
      p.wxPolicy.rwxMapJitPages = 0 ∧ p.wxPolicy.jsNanBoxing64Bit = false ∧ p.wxPolicy.jsValueBytes64Bit = 16 ∧
      p.wxPolicy.libcefLoadedInProcess = false) :
    ∀ q ∈ joinProcessTaintV5 ps pid added, (q.plane.isPlaneA = true ∨ q.plane.isPlaneC = true) →
      q.wxPolicy.allowJit = false ∧ q.wxPolicy.acgEnabled = true ∧ q.wxPolicy.denyPtraceAttach = true ∧
      q.wxPolicy.rwxMapJitPages = 0 ∧ q.wxPolicy.jsNanBoxing64Bit = false ∧ q.wxPolicy.jsValueBytes64Bit = 16 ∧
      q.wxPolicy.libcefLoadedInProcess = false := by
  intro q hq hpl; unfold joinProcessTaintV5 at hq; rw [List.mem_map] at hq; rcases hq with ⟨p, hp, rfl⟩
  have hm := taintOneV5_preserves_meta pid added p; rw [hm.2.1] at hpl; rw [hm.2.2.2.2]; exact hwx p hp hpl

private theorem confidentiality_join_isConfidential_v5 (a b : Confidentiality) :
    (a.join b).isConfidential = (a.isConfidential || b.isConfidential) := by cases a <;> cases b <;> rfl

private theorem extend_consumed_camel_v5 {s : KernelStateV5} {nonce : Nat} (hcamel : CamelNonExfiltrationInvV5 s) :
    ∀ e ∈ s.egressLogs, e.taint.integrity.isUntrusted = false ∧
      (e.taint.confidentiality.isConfidential = true →
        ∃ n k, e.hitlNonce = some n ∧ e.hitlKeyId = some k ∧ n ∈ (nonce :: s.consumedNonces) ∧ k ∈ s.initialTrustedKeys) := by
  intro e he; have ⟨hu, hc⟩ := hcamel e he; refine ⟨hu, fun hconf => ?_⟩
  rcases hc hconf with ⟨n, k, hn, hk, hmem, hkey⟩; exact ⟨n, k, hn, hk, List.Mem.tail _ hmem, hkey⟩

/-! ### The 10 Inherited Security Theorems + Vura v5.0 Scheme Isolation & Dual-Plane W^X Theorems -/

theorem v5_non_kernel_cannot_read_raw_vault (s : KernelStateV5) (pid itemId reqProf : Nat) (reqInc : Bool)
    (proc : ProcessRecordV5) (hfind : findProcessV5 s.processes pid = some proc)
    (hnotVault : proc.plane.canReadRawVault = false) :
    (kernelStepV5 s (.readVault pid itemId reqProf reqInc)).decision = .rejected := by
  simp [kernelStepV5, hfind]; cases findVaultItem s.vaultItems itemId with | none => rfl | some _ => simp [hnotVault]

theorem v5_storage_partition_noninterference (s : KernelStateV5) (pid : Nat) (proc : ProcessRecordV5)
    (target : PartitionKey) (lbl : Label) (hfind : findProcessV5 s.processes pid = some proc)
    (hne : proc.partition ≠ target) :
    (kernelStepV5 s (.readStorage pid target lbl)).decision = .rejected := by
  simp only [kernelStepV5, hfind]; split
  · rfl
  · simp [hne]

theorem v5_kernel_and_hosts_never_commit_doc (s : KernelStateV5) (pid navId : Nat) (proc : ProcessRecordV5)
    (hfind : findProcessV5 s.processes pid = some proc) (hnoHost : ∀ sch, proc.plane.canHostScheme sch = false) :
    (kernelStepV5 s (.commitNav pid navId)).decision = .rejected := by
  simp [kernelStepV5, hfind]
  cases findPendingNavV5 s.pendingNavs navId with | none => rfl | some nav => simp [hnoHost nav.targetPrincipal.scheme]

theorem v5_untrusted_or_unauthorized_cannot_mutate (s : KernelStateV5) (pid : Nat) (kind : HitlActionKind)
    (payloadHash destSiteId targetProf : Nat) (targetInc : Bool) (r : HitlReceipt) (proc : ProcessRecordV5)
    (hfind : findProcessV5 s.processes pid = some proc)
    (hbad : proc.taint.integrity.isUntrusted = true ∨ proc.plane.canPerformPrivilegedMutation = false ∨
            (kind = .autofillVault ∧ proc.plane.canReadRawVault = false)) :
    (kernelStepV5 s (.performMutation pid kind payloadHash destSiteId targetProf targetInc r)).decision = .rejected := by
  simp only [kernelStepV5, hfind]
  cases kind == HitlActionKind.egress with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; rcases hbad with hunt | hpl | ⟨haf, hnov⟩
    · simp [hunt]
    · simp [hpl]
    · subst haf; split
      · rfl
      · simp [hnov]

theorem v5_oopif_full_partition_and_scheme_binding_sound (s : KernelStateV5) (parentPid childPid navId : Nat)
    (parentDoc : CommittedDocV5) (childProc : ProcessRecordV5) (nav : PendingNavV5)
    (hpdoc : findDocByPidV5 s.committedDocs parentPid = some parentDoc)
    (hcproc : findProcessV5 s.processes childPid = some childProc)
    (hnav : findPendingNavV5 s.pendingNavs navId = some nav)
    (hbad : nav.targetPartition ≠ parentDoc.partition ∨ validOopifSchemePair parentDoc.principal.scheme nav.targetPrincipal.scheme = false) :
    (kernelStepV5 s (.commitSubframeOopif parentPid childPid navId)).decision = .rejected := by
  simp only [kernelStepV5, hpdoc, hcproc, hnav]
  rcases hbad with hne | hsch
  · split
    · rfl
    · simp [hne]
  · simp [hsch]

theorem v5_egress_hitl_strictly_bound_sound (s : KernelStateV5) (pid payloadHash destSiteId reqProf : Nat)
    (reqInc : Bool) (proc : ProcessRecordV5) (r : HitlReceipt)
    (hfind : findProcessV5 s.processes pid = some proc) (hconf : proc.taint.confidentiality.isConfidential = true)
    (hbad : r.actionKind ≠ .egress ∨ r.payloadHash ≠ payloadHash ∨ r.destSiteId ≠ destSiteId ∨
            r.sigVerified = false ∨ s.consumedNonces.contains r.nonce = true ∨ s.trustedKeyIds.contains r.keyId = false) :
    (kernelStepV5 s (.emitEgress pid payloadHash destSiteId reqProf reqInc (some r))).decision = .rejected := by
  simp only [kernelStepV5, hfind]
  cases proc.taint.integrity.isUntrusted with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; split
    · rfl
    · simp only [validHitlForV5]; rcases hbad with hkind | hhash | hdest | hsig | hrep | hrev
      · simp [hkind]
      · simp [hhash]
      · simp [hdest]
      · simp [hsig]
      · simp [List.contains_iff_mem.mp hrep]
      · have hnotMem : r.keyId ∉ s.trustedKeyIds := fun hm => by rw [List.contains_iff_mem.mpr hm] at hrev; cases hrev
        simp [hnotMem]

theorem v5_vault_read_monotonically_taints_process (pid : Nat) (conf : Confidentiality)
    (hconf : conf.isConfidential = true) (p : ProcessRecordV5) (hp : p.pid = pid) :
    (taintOneV5 pid { integrity := .trustedUser, confidentiality := conf } p).taint.confidentiality.isConfidential = true := by
  unfold taintOneV5; simp [beq_iff_eq.mpr hp, Label.join, confidentiality_join_isConfidential_v5, hconf]

theorem v5_incognito_purge_zero_residue_sound (s : KernelStateV5) (profileId : Nat) :
    let s' := (kernelStepV5 s (.purgeIncognitoPartition profileId)).state
    (∀ p ∈ s'.processes, isTargetIncognito profileId p.partition = false) ∧
    (∀ n ∈ s'.pendingNavs, isTargetIncognito profileId n.targetPartition = false) ∧
    (∀ d ∈ s'.committedDocs, isTargetIncognito profileId d.partition = false) ∧
    (∀ v ∈ s'.vaultItems, isTargetIncognito profileId v.ownerPartition = false) ∧
    (∀ vl ∈ s'.vaultLogs, isTargetIncognito profileId vl.itemOwnerPartition = false ∧ isTargetIncognitoPair profileId vl.reqProfileId vl.reqIncognito = false) ∧
    (∀ sl ∈ s'.storageLogs, isTargetIncognito profileId sl.targetPartition = false) ∧
    (∀ el ∈ s'.egressLogs, isTargetIncognito profileId el.sourcePartition = false ∧ isTargetIncognitoPair profileId el.reqProfileId el.reqIncognito = false) ∧
    (∀ wl ∈ s'.writeLogs, isTargetIncognito profileId wl.sourcePartition = false ∧ isTargetIncognitoPair profileId wl.targetProfileId wl.targetIncognito = false) ∧
    (∀ ml ∈ s'.memoryMapLogs, isTargetIncognito profileId ml.partition = false) ∧
    (∀ rl ∈ s'.sopResetLogs, isTargetIncognito profileId rl.partition = false) := by
  dsimp only [kernelStepV5]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.partition <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.targetPartition <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.partition <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.ownerPartition <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2
    cases h1 : isTargetIncognito profileId x.itemOwnerPartition <;> cases h2 : isTargetIncognitoPair profileId x.reqProfileId x.reqIncognito <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.targetPartition <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2
    cases h1 : isTargetIncognito profileId x.sourcePartition <;> cases h2 : isTargetIncognitoPair profileId x.reqProfileId x.reqIncognito <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2
    cases h1 : isTargetIncognito profileId x.sourcePartition <;> cases h2 : isTargetIncognitoPair profileId x.targetProfileId x.targetIncognito <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.partition <;> simp_all
  · intro x hx; have h := (List.mem_filter.mp hx).2; cases hb : isTargetIncognito profileId x.partition <;> simp_all

theorem v5_revoked_key_cannot_authorize_mutation (s : KernelStateV5) (pid : Nat) (kind : HitlActionKind)
    (payloadHash destSiteId targetProf : Nat) (targetInc : Bool) (r : HitlReceipt) :
    let s' := (kernelStepV5 s (.revokeKey r.keyId)).state
    (kernelStepV5 s' (.performMutation pid kind payloadHash destSiteId targetProf targetInc r)).decision = .rejected := by
  dsimp only [kernelStepV5]
  cases findProcessV5 s.processes pid with
  | none => rfl
  | some _ =>
    dsimp only; split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · have hnotmem : r.keyId ∉ s.trustedKeyIds.filter (fun k => k != r.keyId) := fun hm => by
                have hpred := (List.mem_filter.mp hm).2; simp at hpred
              simp [validHitlForV5, hnotmem]

theorem v5_scoped_kernel_task_preserves_public_egress_liveness (kprof : Nat) (vault : List VaultItem) :
    let p : PartitionKey := { profileId := kprof, isIncognito := false, workspaceId := 1, topLevelSiteId := 0 }
    let s0 := KernelStateV5.init kprof [7] ({ itemId := 1, ownerPartition := p, confidentiality := .secretVault } :: vault)
    let s1 := (kernelStepV5 s0 (.spawnProcess 10 .planeAKernelTask p arch4sDefaultWx)).state
    let s2 := (kernelStepV5 s1 (.readVault 10 1 kprof false)).state
    (kernelStepV5 s2 (.emitEgress 0 123 456 kprof false none)).decision = .allowed := by
  simp [KernelStateV5.init, kernelStepV5, wxValidForPlane, ExecPlaneV5.requiresArch4sWx, ExecPlaneV5.isPlaneA,
        arch4sDefaultWx, HardwareWxPolicyV5.satisfiesArch4sWx, findProcessV5, findVaultItem, joinProcessTaintV5,
        taintOneV5, defaultTaintForPlaneV5, ExecPlaneV5.canReadRawVault, Integrity.isUntrusted, Confidentiality.isConfidential]

/-- Vura v5.0 Pillar 1 (`vura://` vs `vrb://` & open-web Zero Privilege Escalation). -/
theorem v5_vura_vs_vrb_scheme_isolation_sound
    (s : KernelStateV5) (pid navId itemId reqProf : Nat) (reqInc : Bool)
    (proc : ProcessRecordV5) (vuraPr : SitePrincipalV5) (nav : PendingNavV5)
    (newPart : PartitionKey) (newLbl : Label) (corb bv : Bool)
    (kind : HitlActionKind) (hash dest tProf : Nat) (tInc : Bool) (r : HitlReceipt)
    (hproc : findProcessV5 s.processes pid = some proc)
    (hvrbPlane : proc.plane = .planeAVrbThirdPartyApp) (hvuraSch : vuraPr.scheme = .vuraInternal) :
    (kernelStepV5 s (.lockProcess pid vuraPr)).decision = .rejected ∧
    (findPendingNavV5 s.pendingNavs navId = some nav → nav.targetPrincipal.scheme = .vuraInternal →
      (kernelStepV5 s (.commitNav pid navId)).decision = .rejected) ∧
    (nav.targetPrincipal.scheme = .vuraInternal → nav.initiatorTrustedChrome = false →
      nav.initiatorScheme ≠ .vuraInternal → (kernelStepV5 s (.registerPendingNav nav)).decision = .rejected) ∧
    (findPendingNavV5 s.pendingNavs navId = some nav →
      (nav.targetPrincipal.scheme = .vrbPackage ∨ nav.targetPrincipal.scheme.isWebContent = true) →
      (kernelStepV5 s (.redirectPendingNav navId vuraPr newPart newLbl corb bv)).decision = .rejected) ∧
    (kernelStepV5 s (.readVault pid itemId reqProf reqInc)).decision = .rejected ∧
    (kernelStepV5 s (.performMutation pid kind hash dest tProf tInc r)).decision = .rejected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [kernelStepV5, hproc, hvrbPlane, hvuraSch, ExecPlaneV5.canHostScheme]
  · intro hfindNav htv; simp [kernelStepV5, hproc, hfindNav, hvrbPlane, htv, ExecPlaneV5.canHostScheme]
  · intro ht hchr hne
    have hbeq : (nav.initiatorScheme == .vuraInternal) = false := beq_false_of_ne hne
    simp [kernelStepV5, validSchemeInitiation, ht, hchr, hbeq]
  · intro hfindNav hold
    rcases hold with hvrb | hweb
    · simp [kernelStepV5, hfindNav, hvrb, hvuraSch, validSchemeRedirect, UrlSchemeV5.isWebContent]
    · cases hs : nav.targetPrincipal.scheme <;>
        simp [kernelStepV5, hfindNav, hs, hvuraSch, validSchemeRedirect, UrlSchemeV5.isWebContent] at hweb ⊢
  · exact v5_non_kernel_cannot_read_raw_vault s pid itemId reqProf reqInc proc hproc (by rw [hvrbPlane]; rfl)
  · exact v5_untrusted_or_unauthorized_cannot_mutate s pid kind hash dest tProf tInc r proc hproc (Or.inr (Or.inl (by rw [hvrbPlane]; rfl)))

/-- Vura v5.0 Pillar 2 (Unconditional Plane A & Plane C `allow-jit=false / ACG=true` Hardware W^X). -/
theorem v5_plane_a_and_plane_c_allow_jit_false_wx_sound
    (s : KernelStateV5) (pid : Nat) (plane : ExecPlaneV5) (part : PartitionKey)
    (wx : HardwareWxPolicyV5) (proc : ProcessRecordV5) (pages : Nat) (w x mapJit : Bool)
    (hplaneAC : plane.isPlaneA = true ∨ plane.isPlaneC = true)
    (hwxBad : wx.allowJit = true ∨ wx.acgEnabled = false ∨ wx.denyPtraceAttach = false ∨
              wx.rwxMapJitPages ≠ 0 ∨ wx.jsNanBoxing64Bit = true ∨ wx.jsValueBytes64Bit ≠ 16 ∨
              wx.libcefLoadedInProcess = true)
    (hfind : findProcessV5 s.processes pid = some proc)
    (hprocAC : proc.plane.isPlaneA = true ∨ proc.plane.isPlaneC = true)
    (hmapBad : (w = true ∧ x = true) ∨ mapJit = true) :
    (kernelStepV5 s (.spawnProcess pid plane part wx)).decision = .rejected ∧
    (kernelStepV5 s (.mapMemoryPages pid pages w x mapJit)).decision = .rejected := by
  have hreq1 := requiresArch4sWx_of_plane_a_or_c plane hplaneAC
  have hreq2 := requiresArch4sWx_of_plane_a_or_c proc.plane hprocAC
  have hsatFalse : wx.satisfiesArch4sWx = false := by
    cases hs : wx.satisfiesArch4sWx with
    | false => rfl
    | true =>
      have hp := satisfiesArch4sWx_props wx hs
      rcases hwxBad with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · rw [hp.1] at h1; cases h1
      · rw [hp.2.1] at h2; cases h2
      · rw [hp.2.2.1] at h3; cases h3
      · exact False.elim (h4 hp.2.2.2.1)
      · rw [hp.2.2.2.2.1] at h5; cases h5
      · exact False.elim (h6 hp.2.2.2.2.2.1)
      · rw [hp.2.2.2.2.2.2] at h7; cases h7
  refine ⟨by simp [kernelStepV5, wxValidForPlane, hreq1, hsatFalse], ?_⟩
  simp only [kernelStepV5, hfind]
  cases pages == 0 with
  | true => simp
  | false =>
    rcases hmapBad with ⟨hw, hx⟩ | hj
    · simp [hreq2, hw, hx]
    · simp [hreq2, hj]

theorem v5_sop_watermark_reset_sound (s : KernelStateV5) (pid : Nat) (dirty cross : Bool)
    (hneedSwap : dirty = true ∨ cross = true) :
    (kernelStepV5 s (.resetJsGlobalWatermark pid dirty cross false)).decision = .rejected := by
  simp only [kernelStepV5]; cases findProcessV5 s.processes pid with
  | none => rfl
  | some _ =>
    dsimp only; split
    · rfl
    · rcases hneedSwap with hd | hc
      · simp [hd]
      · simp [hc]

theorem init_satisfies_v5_invariant (kprof : Nat) (trustedKeys : List Nat) (vault : List VaultItem) :
    VuraV5SafetyInvariant (KernelStateV5.init kprof trustedKeys vault) := by
  refine ⟨⟨?_, ?_, ⟨_, List.Mem.head _, rfl, rfl, rfl, rfl⟩⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, fun _ hk => hk, ?_, ⟨?_, List.nodup_nil⟩⟩
  · intro p1 hp1 p2 hp2 _; cases hp1 with
    | head => cases hp2 with | head => rfl | tail _ hm => cases hm
    | tail _ hm => cases hm
  · intro p hp; cases hp with | head => exact List.Mem.head _ | tail _ hm => cases hm
  · intro _ hd; cases hd
  · intro _ hd; cases hd
  · intro _ hd; cases hd
  · intro p hp _; cases hp with | head => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | tail _ hm => cases hm
  · intro _ hm; cases hm
  · intro _ hr; cases hr
  · intro _ hv; cases hv
  · intro _ hs; cases hs
  · intro _ he; cases he
  · intro _ hw; cases hw

theorem step_preserves_v5_invariant (s : KernelStateV5) (op : KernelOpV5) (hinv : VuraV5SafetyInvariant s) :
    VuraV5SafetyInvariant (kernelStepV5 s op).state := by
  have ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩ := hinv
  cases op with
  | spawnProcess pid plane partition wxPolicy =>
    simp only [kernelStepV5]
    by_cases hbad : (s.allocatedPids.contains pid || (plane == ExecPlaneV5.planeAKernel) || !(wxValidForPlane plane wxPolicy)) = true
    · simp only [hbad, ↓reduceIte]; exact hinv
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hparts : pid ∉ s.allocatedPids ∧ wxValidForPlane plane wxPolicy = true := by
        simp [Bool.or_eq_true] at hbad; exact ⟨hbad.1.1, hbad.2⟩
      have hnotProc : ∀ p ∈ s.processes, p.pid ≠ pid := fun p hp heq => hparts.1 (by rw [← heq]; exact huniq.2.1 p hp)
      rcases huniq.2.2 with ⟨pk, hpk, hpk0, hpkPlane, hpkInc, hpkWx⟩
      refine ⟨⟨?_, ?_, ⟨pk, List.Mem.tail _ hpk, hpk0, hpkPlane, hpkInc, hpkWx⟩⟩, ?_, hiso, hscheme, ⟨?_, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
      · intro p1 hp1 p2 hp2 hpid
        cases hp1 with
        | head => cases hp2 with | head => rfl | tail _ hm2 => exact False.elim (hnotProc p2 hm2 hpid.symm)
        | tail _ hm1 => cases hp2 with | head => exact False.elim (hnotProc p1 hm1 hpid) | tail _ hm2 => exact huniq.1 p1 hm1 p2 hm2 hpid
      · intro p hp; cases hp with | head => exact List.Mem.head _ | tail _ hm => exact List.Mem.tail _ (huniq.2.1 p hm)
      · intro d hd; rcases hdocs d hd with ⟨⟨p, hp, hpid, hppl, hhost, hlock, hpart⟩, hsig, hpp, hps⟩
        exact ⟨⟨p, List.Mem.tail _ hp, hpid, hppl, hhost, hlock, hpart⟩, hsig, hpp, hps⟩
      · intro p hp hpl; cases hp with
        | head =>
          have hreq := requiresArch4sWx_of_plane_a_or_c plane hpl
          have hvalid := hparts.2; simp [wxValidForPlane, hreq] at hvalid; exact satisfiesArch4sWx_props wxPolicy hvalid
        | tail _ hm => exact hwxProc p hm hpl

  | terminateProcess pid =>
    simp only [kernelStepV5]
    cases hfind : findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      dsimp only
      by_cases hkern : (proc.plane == ExecPlaneV5.planeAKernel) = true
      · simp only [hkern, ↓reduceIte]; exact hinv
      · simp only [hkern, Bool.false_eq_true, ↓reduceIte]
        have ⟨hprocMem, hprocPidBeq⟩ := mem_of_find?_some_v5 hfind
        have hprocPid : proc.pid = pid := beq_iff_eq.mp hprocPidBeq
        rcases huniq.2.2 with ⟨pk, hpk, hpk0, hpkPlane, hpkInc, hpkWx⟩
        have hpkNe : pk.pid ≠ pid := fun heq => by
          have heqP := huniq.1 pk hpk proc hprocMem (by rw [heq, hprocPid])
          rw [← heqP, hpkPlane] at hkern; simp at hkern
        let s' : KernelStateV5 := { s with processes := s.processes.filter (fun p => p.pid != pid), committedDocs := s.committedDocs.filter (fun d => d.pid != pid) }
        have huniq' : UniquePidsV5 s' :=
          ⟨fun p1 hp1 p2 hp2 hpid => huniq.1 p1 (List.mem_filter.mp hp1).1 p2 (List.mem_filter.mp hp2).1 hpid,
           fun p hp => huniq.2.1 p (List.mem_filter.mp hp).1,
           ⟨pk, List.mem_filter.mpr ⟨hpk, bne_iff_ne.mpr hpkNe⟩, hpk0, hpkPlane, hpkInc, hpkWx⟩⟩
        have hdocs' : DocsRespectProcessLockV5 s' := fun d hd => by
          have ⟨hdMem, hdNe⟩ := List.mem_filter.mp hd
          rcases hdocs d hdMem with ⟨⟨p, hp, hpid, hppl, hhost, hlock, hpart⟩, hsig, hpp, hps⟩
          exact ⟨⟨p, List.mem_filter.mpr ⟨hp, by rw [hpid]; exact hdNe⟩, hpid, hppl, hhost, hlock, hpart⟩, hsig, hpp, hps⟩
        exact ⟨huniq', hdocs', site_isolation_of_unique_and_docs_v5 s' huniq' hdocs', scheme_isolation_of_docs_v5 s' hdocs',
               ⟨fun p hp hpl => hwxProc p (List.mem_filter.mp hp).1 hpl, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩

  | lockProcess pid principal =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some p =>
      dsimp only
      by_cases hbad : (!(p.plane.canHostScheme principal.scheme) || ((principal.scheme == UrlSchemeV5.vuraInternal) && !principal.signedFirstPartyManifest)) = true
      · simp [hbad]; exact hinv
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        cases p.lock with
        | unlocked =>
          dsimp only
          have hdocs' : DocsRespectProcessLockV5 { s with processes := setProcessLockV5 s.processes pid principal } := fun d hd => by
            rcases hdocs d hd with ⟨⟨q, hq, hpid, hqpl, hhost, hqlock, hqpart⟩, hsig, hpp, hps⟩
            exact ⟨⟨q, setProcessLockV5_mem_locked s.processes pid principal hq hqlock, hpid, hqpl, hhost, hqlock, hqpart⟩, hsig, hpp, hps⟩
          exact ⟨uniquePidsV5_setProcessLock s pid principal huniq, hdocs', hiso, hscheme,
                 ⟨wx_inv_setProcessLock s.processes pid principal hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
        | locked _ => dsimp only; split <;> exact hinv

  | registerPendingNav nav => simp only [kernelStepV5]; split <;> exact hinv

  | redirectPendingNav navId newPrincipal newPartition newLabel newCorbAllowed browserValidated =>
    simp only [kernelStepV5]
    cases findPendingNavV5 s.pendingNavs navId with
    | none => dsimp only; exact hinv
    | some _ => dsimp only; split <;> exact ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩

  | commitNav pid navId =>
    simp only [kernelStepV5]
    cases hproc : findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      cases findPendingNavV5 s.pendingNavs navId with
      | none => dsimp only; exact hinv
      | some nav =>
        dsimp only
        by_cases hvalid : (!(proc.plane.canHostScheme nav.targetPrincipal.scheme) || ((nav.targetPrincipal.scheme == UrlSchemeV5.vuraInternal) && !nav.targetPrincipal.signedFirstPartyManifest) || !nav.browserValidated || !nav.corbOrbAllowed) = true
        · simp [hvalid]; exact hinv
        · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
          have hhostTrue : proc.plane.canHostScheme nav.targetPrincipal.scheme = true := by cases hh : proc.plane.canHostScheme nav.targetPrincipal.scheme <;> simp [hh] at hvalid ⊢
          have hsigOk : nav.targetPrincipal.scheme = .vuraInternal → nav.targetPrincipal.signedFirstPartyManifest = true := fun hv => by
            cases hs : nav.targetPrincipal.signedFirstPartyManifest <;> simp [hv, hs] at hvalid ⊢
          by_cases hpartNe : (proc.partition != nav.targetPartition) = true
          · simp [hpartNe]; exact hinv
          · simp only [hpartNe, Bool.false_eq_true, ↓reduceIte]
            cases hlock : proc.lock with
            | unlocked => dsimp only; exact hinv
            | locked lockedPrincipal =>
              dsimp only
              by_cases hpr : (lockedPrincipal == nav.targetPrincipal) = true
              · simp only [hpr, ↓reduceIte]
                have ⟨hprocMem, hprocPidBeq⟩ := mem_of_find?_some_v5 hproc
                have hpartEq : proc.partition = nav.targetPartition := beq_iff_eq.mp (by cases hb : (proc.partition == nav.targetPartition) <;> simp [bne, hb] at hpartNe ⊢)
                let newDoc : CommittedDocV5 := { pid := pid, plane := proc.plane, principal := nav.targetPrincipal, partition := nav.targetPartition, parentPartition := none, parentScheme := none }
                let s' : KernelStateV5 := { s with processes := joinProcessTaintV5 s.processes pid nav.contentLabel, pendingNavs := removePendingNavV5 s.pendingNavs navId, committedDocs := newDoc :: s.committedDocs }
                have huniq' : UniquePidsV5 s' := uniquePidsV5_joinTaint_raw s.processes s.allocatedPids pid nav.contentLabel huniq
                have hdocs' : DocsRespectProcessLockV5 s' := fun d hd => by
                  cases hd with
                  | head =>
                    rcases joinTaintV5_exists_same_meta s.processes pid nav.contentLabel hprocMem with ⟨q, hq, hqpid, hqpl, hqlock, hqpart, _⟩
                    refine ⟨⟨q, hq, by rw [hqpid, beq_iff_eq.mp hprocPidBeq], hqpl, by rw [hqpl, hhostTrue], by rw [hqlock, hlock, beq_iff_eq.mp hpr], by rw [hqpart, hpartEq]⟩, hsigOk, ?_, ?_⟩
                    · intro _ h; cases h
                    · intro _ h; cases h
                  | tail _ hmem => exact docs_preserved_on_joinTaint s pid nav.contentLabel hdocs d hmem
                exact ⟨huniq', hdocs', site_isolation_of_unique_and_docs_v5 s' huniq' hdocs', scheme_isolation_of_docs_v5 s' hdocs',
                       ⟨wx_inv_joinTaint s.processes pid nav.contentLabel hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
              · simp [hpr]; exact hinv

  | commitSubframeOopif parentPid childPid navId =>
    simp only [kernelStepV5]
    cases findDocByPidV5 s.committedDocs parentPid with
    | none => dsimp only; exact hinv
    | some parentDoc =>
      cases hproc : findProcessV5 s.processes childPid with
      | none => dsimp only; exact hinv
      | some childProc =>
        cases findPendingNavV5 s.pendingNavs navId with
        | none => dsimp only; exact hinv
        | some nav =>
          dsimp only
          by_cases hvalid : (!(childProc.plane.canHostScheme nav.targetPrincipal.scheme) || ((nav.targetPrincipal.scheme == UrlSchemeV5.vuraInternal) && !nav.targetPrincipal.signedFirstPartyManifest) || !(validOopifSchemePair parentDoc.principal.scheme nav.targetPrincipal.scheme) || !nav.browserValidated || !nav.corbOrbAllowed) = true
          · simp [hvalid]; exact hinv
          · simp only [hvalid, Bool.false_eq_true, ↓reduceIte]
            have hhostTrue : childProc.plane.canHostScheme nav.targetPrincipal.scheme = true := by cases hh : childProc.plane.canHostScheme nav.targetPrincipal.scheme <;> simp [hh] at hvalid ⊢
            have hsigOk : nav.targetPrincipal.scheme = .vuraInternal → nav.targetPrincipal.signedFirstPartyManifest = true := fun hv => by
              cases hs : nav.targetPrincipal.signedFirstPartyManifest <;> simp [hv, hs] at hvalid ⊢
            have hoopOk : validOopifSchemePair parentDoc.principal.scheme nav.targetPrincipal.scheme = true := by
              cases ho : validOopifSchemePair parentDoc.principal.scheme nav.targetPrincipal.scheme <;> simp [ho] at hvalid ⊢
            by_cases hppNe : (nav.targetPartition != parentDoc.partition) = true
            · simp [hppNe]; exact hinv
            · simp only [hppNe, Bool.false_eq_true, ↓reduceIte]
              by_cases hpartNe : (childProc.partition != nav.targetPartition) = true
              · simp [hpartNe]; exact hinv
              · simp only [hpartNe, Bool.false_eq_true, ↓reduceIte]
                cases hlock : childProc.lock with
                | unlocked => dsimp only; exact hinv
                | locked lockedPrincipal =>
                  dsimp only
                  by_cases hpr : (lockedPrincipal == nav.targetPrincipal) = true
                  · simp only [hpr, ↓reduceIte]
                    have ⟨hprocMem, hprocPidBeq⟩ := mem_of_find?_some_v5 hproc
                    have hppEq : nav.targetPartition = parentDoc.partition := beq_iff_eq.mp (by cases hb : (nav.targetPartition == parentDoc.partition) <;> simp [bne, hb] at hppNe ⊢)
                    have hpartEq : childProc.partition = nav.targetPartition := beq_iff_eq.mp (by cases hb : (childProc.partition == nav.targetPartition) <;> simp [bne, hb] at hpartNe ⊢)
                    let newDoc : CommittedDocV5 := { pid := childPid, plane := childProc.plane, principal := nav.targetPrincipal, partition := nav.targetPartition, parentPartition := some parentDoc.partition, parentScheme := some parentDoc.principal.scheme }
                    let s' : KernelStateV5 := { s with processes := joinProcessTaintV5 s.processes childPid nav.contentLabel, pendingNavs := removePendingNavV5 s.pendingNavs navId, committedDocs := newDoc :: s.committedDocs }
                    have huniq' : UniquePidsV5 s' := uniquePidsV5_joinTaint_raw s.processes s.allocatedPids childPid nav.contentLabel huniq
                    have hdocs' : DocsRespectProcessLockV5 s' := fun d hd => by
                      cases hd with
                      | head =>
                        rcases joinTaintV5_exists_same_meta s.processes childPid nav.contentLabel hprocMem with ⟨q, hq, hqpid, hqpl, hqlock, hqpart, _⟩
                        refine ⟨⟨q, hq, by rw [hqpid, beq_iff_eq.mp hprocPidBeq], hqpl, by rw [hqpl, hhostTrue], by rw [hqlock, hlock, beq_iff_eq.mp hpr], by rw [hqpart, hpartEq]⟩, hsigOk, ?_, ?_⟩
                        · intro ppart hs; injection hs with hp; rw [← hp]; exact hppEq
                        · intro psch hs; injection hs with hps; rw [← hps]; exact hoopOk
                      | tail _ hmem => exact docs_preserved_on_joinTaint s childPid nav.contentLabel hdocs d hmem
                    exact ⟨huniq', hdocs', site_isolation_of_unique_and_docs_v5 s' huniq' hdocs', scheme_isolation_of_docs_v5 s' hdocs',
                           ⟨wx_inv_joinTaint s.processes childPid nav.contentLabel hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
                  · simp [hpr]; exact hinv

  | readStorage pid targetPartition dataLabel =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      dsimp only
      by_cases hr2 : (proc.plane.canReadRawVault && dataLabel.integrity.isUntrusted) = true
      · simp [hr2]; exact hinv
      · simp only [hr2, Bool.false_eq_true, ↓reduceIte]
        by_cases hpeq : (proc.partition == targetPartition) = true
        · simp only [hpeq, ↓reduceIte]
          let s' : KernelStateV5 := { s with processes := joinProcessTaintV5 s.processes pid dataLabel, storageLogs := { pid := pid, procPartition := proc.partition, targetPartition := targetPartition } :: s.storageLogs }
          have huniq' : UniquePidsV5 s' := uniquePidsV5_joinTaint_raw s.processes s.allocatedPids pid dataLabel huniq
          have hdocs' : DocsRespectProcessLockV5 s' := fun d hd => docs_preserved_on_joinTaint s pid dataLabel hdocs d hd
          have hstor' : StoragePartitionAuditInvV5 s' := fun st hst => by
            cases hst with | head => exact beq_iff_eq.mp hpeq | tail _ hm => exact hstor st hm
          exact ⟨huniq', hdocs', site_isolation_of_unique_and_docs_v5 s' huniq' hdocs', scheme_isolation_of_docs_v5 s' hdocs',
                 ⟨wx_inv_joinTaint s.processes pid dataLabel hwxProc, hwxMap⟩, hsop, hvault, hstor', hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
        · simp [hpeq]; exact hinv

  | readVault pid itemId reqProfileId reqIncognito =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      cases findVaultItem s.vaultItems itemId with
      | none => dsimp only; exact hinv
      | some item =>
        dsimp only
        by_cases hcan : (!proc.plane.canReadRawVault) = true
        · simp [hcan]; exact hinv
        · simp only [hcan, Bool.false_eq_true, ↓reduceIte]
          have hcanTrue : proc.plane.canReadRawVault = true := by cases hc : proc.plane.canReadRawVault <;> simp [hc] at hcan ⊢
          by_cases hscope : ((item.ownerPartition.profileId != reqProfileId) || (item.ownerPartition.isIncognito != reqIncognito)) = true
          · simp [hscope]; exact hinv
          · simp only [hscope, Bool.false_eq_true, ↓reduceIte]
            by_cases htask : ((proc.plane == ExecPlaneV5.planeAKernelTask) && ((proc.partition.profileId != reqProfileId) || (proc.partition.isIncognito != reqIncognito))) = true
            · simp [htask]; exact hinv
            · simp only [htask, Bool.false_eq_true, ↓reduceIte]
              have hprofEq : item.ownerPartition.profileId = reqProfileId := beq_iff_eq.mp (by cases hb : (item.ownerPartition.profileId == reqProfileId) <;> simp [bne, hb] at hscope ⊢)
              have hincEq : item.ownerPartition.isIncognito = reqIncognito := beq_iff_eq.mp (by cases hb : (item.ownerPartition.isIncognito == reqIncognito) <;> simp [bne, hb] at hscope ⊢)
              let vlbl : Label := { integrity := .trustedUser, confidentiality := item.confidentiality }
              let s' : KernelStateV5 := { s with processes := joinProcessTaintV5 s.processes pid vlbl, vaultLogs := { pid := pid, plane := proc.plane, itemId := itemId, reqProfileId := reqProfileId, reqIncognito := reqIncognito, itemOwnerPartition := item.ownerPartition } :: s.vaultLogs }
              have huniq' : UniquePidsV5 s' := uniquePidsV5_joinTaint_raw s.processes s.allocatedPids pid vlbl huniq
              have hdocs' : DocsRespectProcessLockV5 s' := fun d hd => docs_preserved_on_joinTaint s pid vlbl hdocs d hd
              have hvault' : VaultAccessAuditInvV5 s' := fun v hv => by
                cases hv with | head => exact ⟨hcanTrue, hprofEq, hincEq⟩ | tail _ hm => exact hvault v hm
              exact ⟨huniq', hdocs', site_isolation_of_unique_and_docs_v5 s' huniq' hdocs', scheme_isolation_of_docs_v5 s' hdocs',
                     ⟨wx_inv_joinTaint s.processes pid vlbl hwxProc, hwxMap⟩, hsop, hvault', hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩

  | emitEgress pid payloadHash destSiteId reqProfileId reqIncognito mReceipt =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      dsimp only
      by_cases hunt : proc.taint.integrity.isUntrusted = true
      · simp [hunt]; exact hinv
      · simp only [hunt, Bool.false_eq_true, ↓reduceIte]
        have huntFalse : proc.taint.integrity.isUntrusted = false := by cases hu : proc.taint.integrity.isUntrusted <;> simp_all
        by_cases hscope : ((!proc.plane.canReadRawVault) && ((proc.partition.profileId != reqProfileId) || (proc.partition.isIncognito != reqIncognito))) = true
        · simp [hscope]; exact hinv
        · simp only [hscope, Bool.false_eq_true, ↓reduceIte]
          by_cases hconf : proc.taint.confidentiality.isConfidential = true
          · simp only [hconf, ↓reduceIte]
            cases mReceipt with
            | none => dsimp only; exact hinv
            | some r =>
              dsimp only
              by_cases hok : validHitlForV5 s .egress payloadHash destSiteId r = true
              · simp only [hok, ↓reduceIte]
                have hparts : ((((r.sigVerified = true ∧ r.actionKind = .egress) ∧ r.payloadHash = payloadHash) ∧ r.destSiteId = destSiteId) ∧ r.keyId ∈ s.trustedKeyIds) ∧ r.nonce ∉ s.consumedNonces := by
                  simp [validHitlForV5] at hok; exact hok
                refine ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, ?_, ?_⟩
                · intro e he; cases he with
                  | head => exact ⟨huntFalse, fun _ => ⟨r.nonce, r.keyId, rfl, rfl, List.Mem.head _, hkeys r.keyId hparts.1.2⟩⟩
                  | tail _ hm => exact extend_consumed_camel_v5 hcamel e hm
                · refine ⟨fun w hw => ?_, List.nodup_cons.mpr ⟨hparts.2, hnodup⟩⟩
                  have ⟨hpl, hut, haf, hk, hn, ha⟩ := hwrites w hw; exact ⟨hpl, hut, haf, hk, List.Mem.tail _ hn, ha⟩
              · simp [hok]; exact hinv
          · simp only [hconf, Bool.false_eq_true, ↓reduceIte]
            have hconfFalse : proc.taint.confidentiality.isConfidential = false := by cases hc : proc.taint.confidentiality.isConfidential <;> simp_all
            refine ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, ?_, ⟨hwrites, hnodup⟩⟩
            intro e he; cases he with
            | head => exact ⟨huntFalse, fun hc => by rw [hconfFalse] at hc; cases hc⟩
            | tail _ hm => exact hcamel e hm

  | performMutation pid actionKind payloadHash destSiteId targetProfileId targetIncognito receipt =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      dsimp only
      by_cases heg : (actionKind == HitlActionKind.egress) = true
      · simp [heg]; exact hinv
      · simp only [heg, Bool.false_eq_true, ↓reduceIte]
        have hneEg : actionKind ≠ .egress := fun heq => by subst heq; simp at heg
        by_cases hauth : (!proc.plane.canPerformPrivilegedMutation || proc.taint.integrity.isUntrusted) = true
        · simp [hauth]; exact hinv
        · simp only [hauth, Bool.false_eq_true, ↓reduceIte]
          have hplTrue : proc.plane.canPerformPrivilegedMutation = true := by cases hp : proc.plane.canPerformPrivilegedMutation <;> simp [hp] at hauth ⊢
          have hutFalse : proc.taint.integrity.isUntrusted = false := by cases hu : proc.taint.integrity.isUntrusted <;> simp [hu] at hauth ⊢
          by_cases hafAuth : ((actionKind == HitlActionKind.autofillVault) && !proc.plane.canReadRawVault) = true
          · simp [hafAuth]; exact hinv
          · simp only [hafAuth, Bool.false_eq_true, ↓reduceIte]
            by_cases hpanelScope : ((!proc.plane.canReadRawVault) && ((proc.partition.profileId != targetProfileId) || (proc.partition.isIncognito != targetIncognito))) = true
            · simp [hpanelScope]; exact hinv
            · simp only [hpanelScope, Bool.false_eq_true, ↓reduceIte]
              by_cases hafDoc : ((actionKind == HitlActionKind.autofillVault) && !(hasActiveTopLevelDocForSiteV5 s.committedDocs destSiteId targetProfileId targetIncognito)) = true
              · simp [hafDoc]; exact hinv
              · simp only [hafDoc, Bool.false_eq_true, ↓reduceIte]
                by_cases hok : validHitlForV5 s actionKind payloadHash destSiteId receipt = true
                · simp only [hok, ↓reduceIte]
                  have hparts : ((((receipt.sigVerified = true ∧ receipt.actionKind = actionKind) ∧ receipt.payloadHash = payloadHash) ∧ receipt.destSiteId = destSiteId) ∧ receipt.keyId ∈ s.trustedKeyIds) ∧ receipt.nonce ∉ s.consumedNonces := by
                    simp [validHitlForV5] at hok; exact hok
                  have hafProof : actionKind = .autofillVault → proc.plane.canReadRawVault = true ∧ hasActiveTopLevelDocForSiteV5 s.committedDocs destSiteId targetProfileId targetIncognito = true := fun heqAf => by
                    subst heqAf; constructor
                    · cases hv : proc.plane.canReadRawVault <;> simp [hv] at hafAuth ⊢
                    · cases hd : hasActiveTopLevelDocForSiteV5 s.committedDocs destSiteId targetProfileId targetIncognito <;> simp [hd] at hafDoc ⊢
                  refine ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, hsop, hvault, hstor, hkeys, extend_consumed_camel_v5 hcamel, ⟨?_, List.nodup_cons.mpr ⟨hparts.2, hnodup⟩⟩⟩
                  intro w hw; cases hw with
                  | head => exact ⟨hplTrue, hutFalse, hafProof, hkeys receipt.keyId hparts.1.2, List.Mem.head _, hneEg⟩
                  | tail _ hm => have ⟨hpl, hut, haf, hk, hn, ha⟩ := hwrites w hm; exact ⟨hpl, hut, haf, hk, List.Mem.tail _ hn, ha⟩
                · simp [hok]; exact hinv

  | mapMemoryPages pid pageCount writeable executable isMapJit =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      dsimp only
      by_cases hzero : (pageCount == 0) = true
      · simp [hzero]; exact hinv
      · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
        by_cases hwxBad : ((proc.plane.requiresArch4sWx || (proc.plane == ExecPlaneV5.planeBCefHost)) && ((writeable && executable) || isMapJit)) = true
        · simp [hwxBad]; exact hinv
        · simp only [hwxBad, Bool.false_eq_true, ↓reduceIte]
          refine ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, ?_⟩, hsop, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
          intro m hm hpl; cases hm with
          | head =>
            dsimp only
            have hreq := requiresArch4sWx_of_plane_a_or_c proc.plane hpl
            cases writeable <;> cases executable <;> cases isMapJit <;> simp [hreq] at hwxBad ⊢
          | tail _ hrest => exact hwxMap m hrest hpl

  | resetJsGlobalWatermark pid prototypeDirty crossOriginBoundary swappedPristineSnapshot =>
    simp only [kernelStepV5]
    cases findProcessV5 s.processes pid with
    | none => dsimp only; exact hinv
    | some proc =>
      dsimp only
      by_cases hnotC : (proc.plane != ExecPlaneV5.planeCVuraPageWorker) = true
      · simp [hnotC]; exact hinv
      · simp only [hnotC, Bool.false_eq_true, ↓reduceIte]
        have hplC : proc.plane = .planeCVuraPageWorker := beq_iff_eq.mp (by cases hb : (proc.plane == .planeCVuraPageWorker) <;> simp [bne, hb] at hnotC ⊢)
        by_cases hdirtyBad : ((prototypeDirty || crossOriginBoundary) && !swappedPristineSnapshot) = true
        · simp [hdirtyBad]; exact hinv
        · simp only [hdirtyBad, Bool.false_eq_true, ↓reduceIte]
          refine ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, ?_, hvault, hstor, hkeys, hcamel, ⟨hwrites, hnodup⟩⟩
          intro r hr; cases hr with
          | head =>
            dsimp only; refine ⟨hplC, fun hcond => ?_⟩
            cases prototypeDirty <;> cases crossOriginBoundary <;> cases swappedPristineSnapshot <;> simp at hdirtyBad hcond ⊢
          | tail _ hrest => exact hsop r hrest

  | revokeKey keyId =>
    simp only [kernelStepV5]
    exact ⟨huniq, hdocs, hiso, hscheme, ⟨hwxProc, hwxMap⟩, hsop, hvault, hstor, fun k hk => hkeys k (List.mem_filter.mp hk).1, hcamel, ⟨hwrites, hnodup⟩⟩

  | purgeIncognitoPartition profileId =>
    simp only [kernelStepV5]
    rcases huniq.2.2 with ⟨pk, hpk, hpk0, hpkPlane, hpkInc, hpkWx⟩
    have hpkKeep : (!isTargetIncognito profileId pk.partition) = true := by simp [isTargetIncognito, isTargetIncognitoPair, hpkInc]
    let s' := (kernelStepV5 s (.purgeIncognitoPartition profileId)).state
    have huniq' : UniquePidsV5 s' :=
      ⟨fun p1 hp1 p2 hp2 hpid => huniq.1 p1 (List.mem_filter.mp hp1).1 p2 (List.mem_filter.mp hp2).1 hpid,
       fun p hp => huniq.2.1 p (List.mem_filter.mp hp).1,
       ⟨pk, List.mem_filter.mpr ⟨hpk, hpkKeep⟩, hpk0, hpkPlane, hpkInc, hpkWx⟩⟩
    have hdocs' : DocsRespectProcessLockV5 s' := fun d hd => by
      have ⟨hdMem, hdKeep⟩ := List.mem_filter.mp hd
      rcases hdocs d hdMem with ⟨⟨p, hp, hpid, hppl, hhost, hlock, hpart⟩, hsig, hpp, hps⟩
      exact ⟨⟨p, List.mem_filter.mpr ⟨hp, by rw [hpart]; exact hdKeep⟩, hpid, hppl, hhost, hlock, hpart⟩, hsig, hpp, hps⟩
    exact ⟨huniq', hdocs', site_isolation_of_unique_and_docs_v5 s' huniq' hdocs', scheme_isolation_of_docs_v5 s' hdocs',
           ⟨fun p hp hpl => hwxProc p (List.mem_filter.mp hp).1 hpl, fun m hm hpl => hwxMap m (List.mem_filter.mp hm).1 hpl⟩,
           fun r hr => hsop r (List.mem_filter.mp hr).1, fun v hv => hvault v (List.mem_filter.mp hv).1,
           fun st hst => hstor st (List.mem_filter.mp hst).1, hkeys, fun e he => hcamel e (List.mem_filter.mp he).1,
           ⟨fun w hw => hwrites w (List.mem_filter.mp hw).1, hnodup⟩⟩

theorem vura_v5_security_sound (kprof : Nat) (trustedKeys : List Nat)
    (vault : List VaultItem) (ops : List KernelOpV5) :
    VuraV5SafetyInvariant (runTraceV5 (KernelStateV5.init kprof trustedKeys vault) ops) := by
  suffices ∀ s, VuraV5SafetyInvariant s → VuraV5SafetyInvariant (runTraceV5 s ops) from
    this _ (init_satisfies_v5_invariant kprof trustedKeys vault)
  induction ops with
  | nil => intro s hs; exact hs
  | cons op rest ih => intro s hs; exact ih _ (step_preserves_v5_invariant s op hs)

end V5

theorem vura_v5_security_sound (kprof : Nat) (trustedKeys : List Nat)
    (vault : List VaultItem) (ops : List V5.KernelOpV5) :
    V5.VuraV5SafetyInvariant (V5.runTraceV5 (V5.KernelStateV5.init kprof trustedKeys vault) ops) :=
  V5.vura_v5_security_sound kprof trustedKeys vault ops

theorem vura_v5_scheme_isolation :
    ∀ (s : V5.KernelStateV5) (pid navId itemId reqProf : Nat) (reqInc : Bool)
      (proc : V5.ProcessRecordV5) (vuraPr : V5.SitePrincipalV5) (nav : V5.PendingNavV5)
      (newPart : PartitionKey) (newLbl : Label) (corb bv : Bool)
      (kind : HitlActionKind) (hash dest tProf : Nat) (tInc : Bool) (r : HitlReceipt),
      V5.findProcessV5 s.processes pid = some proc →
      proc.plane = .planeAVrbThirdPartyApp → vuraPr.scheme = .vuraInternal →
      (V5.kernelStepV5 s (.lockProcess pid vuraPr)).decision = .rejected ∧
      (V5.findPendingNavV5 s.pendingNavs navId = some nav → nav.targetPrincipal.scheme = .vuraInternal →
        (V5.kernelStepV5 s (.commitNav pid navId)).decision = .rejected) ∧
      (nav.targetPrincipal.scheme = .vuraInternal → nav.initiatorTrustedChrome = false →
        nav.initiatorScheme ≠ .vuraInternal → (V5.kernelStepV5 s (.registerPendingNav nav)).decision = .rejected) ∧
      (V5.findPendingNavV5 s.pendingNavs navId = some nav →
        (nav.targetPrincipal.scheme = .vrbPackage ∨ nav.targetPrincipal.scheme.isWebContent = true) →
        (V5.kernelStepV5 s (.redirectPendingNav navId vuraPr newPart newLbl corb bv)).decision = .rejected) ∧
      (V5.kernelStepV5 s (.readVault pid itemId reqProf reqInc)).decision = .rejected ∧
      (V5.kernelStepV5 s (.performMutation pid kind hash dest tProf tInc r)).decision = .rejected :=
  V5.v5_vura_vs_vrb_scheme_isolation_sound

theorem vura_v5_dual_plane_wx :
    ∀ (s : V5.KernelStateV5) (pid : Nat) (plane : V5.ExecPlaneV5) (part : PartitionKey)
      (wx : V5.HardwareWxPolicyV5) (proc : V5.ProcessRecordV5) (pages : Nat) (w x mapJit : Bool),
      (plane.isPlaneA = true ∨ plane.isPlaneC = true) →
      (wx.allowJit = true ∨ wx.acgEnabled = false ∨ wx.denyPtraceAttach = false ∨
        wx.rwxMapJitPages ≠ 0 ∨ wx.jsNanBoxing64Bit = true ∨ wx.jsValueBytes64Bit ≠ 16 ∨
        wx.libcefLoadedInProcess = true) →
      V5.findProcessV5 s.processes pid = some proc →
      (proc.plane.isPlaneA = true ∨ proc.plane.isPlaneC = true) →
      ((w = true ∧ x = true) ∨ mapJit = true) →
      (V5.kernelStepV5 s (.spawnProcess pid plane part wx)).decision = .rejected ∧
      (V5.kernelStepV5 s (.mapMemoryPages pid pages w x mapJit)).decision = .rejected :=
  V5.v5_plane_a_and_plane_c_allow_jit_false_wx_sound

theorem vura_v5_sop_watermark :
    ∀ (s : V5.KernelStateV5) (pid : Nat) (dirty cross : Bool),
      (dirty = true ∨ cross = true) →
      (V5.kernelStepV5 s (.resetJsGlobalWatermark pid dirty cross false)).decision = .rejected :=
  V5.v5_sop_watermark_reset_sound

end Specs.BrowserUltimateSpec
