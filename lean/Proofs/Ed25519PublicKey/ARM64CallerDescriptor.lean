import Proofs.Ed25519PublicKey.ARM64CallerExpandEntryReplay
import Proofs.Ed25519PublicKey.ARM64CallerIVLiteral
import Proofs.Ed25519PublicKey.ARM64PointResources

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry seedRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions enteredState)
open Crypto.Poly1305.ARM64 (enter_caller)
open Crypto.Reference.SHA512Block (Word)

def CallerSeedLoaded (s : Arm64.State) (seed : Vector UInt8 32) : Prop :=
  ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec

theorem callerExpandPC {windows base s} (path : PublicKeyPlacement windows base s) :
    (publicKeyExpandEntry s).pc = base + 832#64 := by
  have native := linkedBranch_effect (publicKeyExpandSite s) (832#64 - 44#64)
  rw [show (publicKeyExpandEntry s).pc = _ from native.target, path.expandSite, BitVec.add_assoc]
  rfl

theorem expandSaved_sp (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (expandSaved s).sp = s.sp - 160#64 := by
  unfold expandSaved expandSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  change s.sp - 96#64 - 64#64 = _
  rw [BitVec.sub_sub]
  rfl

theorem expandSaved_seedPointer (s : Arm64.State) :
    (expandSaved s).readReg64 .x1 = s.readReg64 .x1 :=
  (decoded_register_frame (· == 1) expandSave s (by decide +kernel)).regs 1 (by decide)

private theorem publicKeySaved_seedPointer (s : Arm64.State) :
    (publicKeySaved s).readReg64 .x0 = s.readReg64 .x0 :=
  (decoded_register_frame (· == 0) publicKeySave s (by decide +kernel)).regs 0 (by decide)

structure CallerDescriptorPlacement (windows : Bool) (s : Arm64.State) : Prop where
  frame : SnapshotFrameGrant (publicKeyExpandEntry s)
  header : ExpandHeaderGrant (expandSaved (publicKeyExpandEntry s))
  payload : CoordinateSnapshotGrant (expandPayloadEntry (publicKeyExpandEntry s)) .x1 0 24
  pointer : (expandSHAEntry windows (publicKeyExpandEntry s)).readReg64 .x0 = s.sp - 448#64

attribute [local irreducible] publicKeyExpandEntry expandSaved expandHeader expandPayloadEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_descriptorPlacementFromEntry {windows base s seed}
    (entered : LinkedPath s (publicKeyExpandEntry s))
    (pc : (publicKeyExpandEntry s).pc = base + 832#64)
    (live : (publicKeyExpandEntry s).status = .Running)
    (code : (expandProgram windows (base + 832#64)).CodeLoaded (publicKeyExpandEntry s).mem)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (source : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loaded : CallerSeedLoaded s seed) :
    CallerDescriptorPlacement windows s ∧
      ∀ i : Fin 32, let sha := expandSHAEntry windows (publicKeyExpandEntry s)
        sha.mem.read8 (sha.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec := by
  let entry := publicKeyExpandEntry s
  let saved := expandSaved entry
  let prepared := expandPayloadEntry entry
  have avail : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have rootAlign : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have words i := publicKey_savedSlot_grants windows s avail read stable write i
  have topFrame := publicKeySaved_effect s aligned frameAligned (fun i => (words i).2)
  have args := publicKeyExpand_arguments s
  have sp : entry.sp = s.sp - 288#64 := args.2.2.2.1.trans topFrame.1
  have stack : PointStackGrants s.sp s := by
    intro off bound
    have grant := publicKey_stackGrants windows s avail read stable write off 8 bound
    cases windows <;> exact grant
  have frame := (snapshotFrame_fromStack 288 avail rootAlign (by decide) (by decide) sp (stack.transport entered)).1
  have savedSP : saved.sp = s.sp - 448#64 := by
    rw [show saved.sp = _ from expandSaved_sp entry frame, sp, BitVec.sub_sub]
    rfl
  obtain ⟨savedPath, savedPC, savedLive⟩ :=
    expand_linkedSaveFromCaller pc live code frame.aligned frame.frameAligned frame.write
  have afterSave := stack.transport (entered.trans savedPath.linked)
  have headGrant : ExpandHeaderGrant saved := by
    constructor
    · unfold Arm64.State.spAligned
      rw [savedSP]
      exact beq_iff_eq.mpr (subAligned s.sp 448 (by omega) (by decide) rootAlign)
    · intro i
      rw [savedSP, inStack s.sp 448 1056 (by decide)]
      have allow := (afterSave (1056 + 8 * i.val) (by have := i.isLt; omega)).2
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at allow
      exact allow
  have header := expandHeader_effect saved headGrant
  have headerSP : (expandHeader entry).sp = s.sp - 448#64 := by
    unfold expandHeader
    exact header.1.trans savedSP
  have headerSource : (expandHeader entry).readReg64 .x1 = s.readReg64 .x0 := by
    unfold expandHeader
    exact header.2.1.trans ((expandSaved_seedPointer entry).trans
      (args.2.2.1.trans (publicKeySaved_seedPointer s)))
  have prepare := expandPayloadEntry_effect entry
  have ptr : prepared.readReg64 .x15 = s.sp - 448#64 := prepare.2.1.trans headerSP
  have sourcePtr : prepared.readReg64 .x1 = s.readReg64 .x0 :=
    prepare.2.2.1.trans headerSource
  obtain ⟨headerSteps, _, _⟩ :=
    expand_linkedHeaderFromCaller savedPC savedLive (savedPath.keepCode code) headGrant
  have headerPath : LinkedPath s (expandHeader entry) :=
    entered.trans (savedPath.linked.trans headerSteps.linked)
  have afterHeader := stack.transport headerPath
  obtain ⟨events, replay⟩ := headerPath
  have atPayload : CoordinateSnapshotGrant prepared .x1 0 24 := by
    constructor
    · intro i
      rw [snapshotSrc, sourcePtr, show (BitVec.ofNat 12 0).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero,
        show prepared.mem = _ from prepare.2.2.2]
      exact replay.keepsReadable _ 8 (source i)
    · intro i
      rw [snapshotDst, ptr, show (BitVec.ofNat 12 24).zeroExtend 64 = 24#64 from rfl,
        inStack s.sp 448 1056 (by decide), show prepared.mem = _ from prepare.2.2.2]
      have allow := (afterHeader (1056 + 24 + 8 * i.val) (by have := i.isLt; omega)).2
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at allow
      exact allow
  have payloadSP : (expandPayload entry).sp = s.sp - 448#64 := by
    exact (expandPayload_stack entry atPayload).trans (prepare.1.trans headerSP)
  have result := (expandArgumentDescriptor windows entry).trans payloadSP
  refine ⟨⟨frame, headGrant, atPayload, result⟩, ?_⟩
  intro i
  have native := expandDescriptorPayload_read windows entry atPayload i
  have atInput := caller_region_contains_offset (seedRegion (s.readReg64 .x0)) geometry.seedValid i.val i.isLt
  have unchanged := replay.frame_outside_exclusive scope (s.readReg64 .x0 + BitVec.ofNat 64 i.val)
    (geometry.separates _ (.inr (.inr (.inl atInput))))
  have held : prepared.mem.read8 (prepared.readReg64 .x1 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec := by
    rw [sourcePtr, show prepared.mem = _ from prepare.2.2.2]
    unfold Arm64.Memory.read8
    rw [unchanged]
    exact loaded i
  exact native.trans held

set_option maxRecDepth 8192 in
theorem publicKey_descriptorPlacement {windows base s seed} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (source : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loaded : CallerSeedLoaded s seed) :
    CallerDescriptorPlacement windows s ∧
      ∀ i : Fin 32, let sha := expandSHAEntry windows (publicKeyExpandEntry s)
        sha.mem.read8 (sha.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec := by
  have replay := publicKey_replays windows base s path
  have branch := linkedBranch_effect (publicKeyExpandSite s) (832#64 - 44#64)
  have live : (publicKeyExpandEntry s).status = .Running := by
    unfold publicKeyExpandEntry
    exact branch.status.trans path.expandLive
  exact publicKey_descriptorPlacementFromEntry replay.linkedExpandEntry (callerExpandPC path) live
    path.expandText geometry aligned frameAligned read stable write source scope loaded

set_option maxRecDepth 8192 in
theorem publicKey_descriptorPlacementFromCaller {windows base s seed}
    (entry : s.pc = base) (running : s.status = .Running)
    (text : (publicKeyProgram base).CodeLoaded s.mem)
    (calleeText : (expandProgram windows (base + 832#64)).CodeLoaded s.mem)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (source : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loaded : CallerSeedLoaded s seed) :
    CallerDescriptorPlacement windows s ∧
      ∀ i : Fin 32, let sha := expandSHAEntry windows (publicKeyExpandEntry s)
        sha.mem.read8 (sha.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  obtain ⟨native, atEntry, alive⟩ :=
    publicKey_linkedEntryEventsFromCaller (windows := windows) entry running text aligned
      frameAligned available read stable write
  exact publicKey_descriptorPlacementFromEntry ⟨_, native⟩ atEntry alive (native.keepsCode calleeText)
    geometry aligned frameAligned read stable write source scope loaded

end Crypto.Ed25519.PublicKey.ARM64
