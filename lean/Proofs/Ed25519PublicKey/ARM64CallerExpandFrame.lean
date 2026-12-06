import Proofs.Ed25519PublicKey.ARM64BoundCaller
import Proofs.SHA512Block.ARM64SeedWrapperOutside
import Proofs.Ed25519PublicKey.ARM64PublicKeyNativeTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry linkedTwiceCoefficient reference)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private theorem savedDistance (sp : Word) (off : Nat) (bound : off < 96)
    (start : Nat) (below : 96 ≤ start) (limit : start ≤ 1504) :
    (sp - 96#64 + BitVec.ofNat 64 off - (sp - BitVec.ofNat 64 start)).toNat = start - 96 + off := by
  have n : (BitVec.ofNat 64 (start - 96) + 96#64) = BitVec.ofNat 64 start := by
    rw [← show BitVec.ofNat 64 96 = 96#64 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel below]
  have p : sp - 96#64 + BitVec.ofNat 64 off =
      sp - BitVec.ofNat 64 start + BitVec.ofNat 64 (start - 96 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← n, ← BitVec.sub_sub]
    rw [show (sp - BitVec.ofNat 64 (start - 96) - 96#64 + BitVec.ofNat 64 (start - 96)) =
        (sp - BitVec.ofNat 64 (start - 96) + BitVec.ofNat 64 (start - 96)) - 96#64 by
      simp only [BitVec.sub_eq_add_neg]
      ac_rfl, BitVec.sub_add_cancel]
  rw [p, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem clamp_keepsOutside (s : Arm64.State) (place : ClampAccess s) (p : Word)
    (low : p ≠ clampOutput s) (high : p ≠ clampOutput s + 31#64) :
    (runDecoded expandClamp s).mem.cells p = s.mem.cells p := by
  rw [clamp_memory s place, clampedMemory]
  exact (cells_write8_outside _ _ _ _ high).trans (cells_write8_outside _ _ _ _ low)

private theorem shaOutside {s sha : Arm64.State}
    (shaSP : sha.sp = s.sp - 448#64) (shaDst : sha.readReg64 .x1 = s.sp - 288#64)
    (off : Nat) (size : off < 96) :
    SeedWrapperOutside sha (s.sp - 96#64 + BitVec.ofNat 64 off) := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 off
  have apart (n : Nat) (lo : 96 ≤ n) (hi : n ≤ 1504) := savedDistance s.sp off size n lo hi
  change SeedWrapperOutside sha p
  constructor
  · rw [shaSP, BitVec.sub_sub, show 448#64 + 96#64 = BitVec.ofNat 64 544 from rfl, apart 544 (by decide) (by decide)]
    omega
  · rw [shaSP, BitVec.sub_sub, show 448#64 + 304#64 = BitVec.ofNat 64 752 from rfl, apart 752 (by decide) (by decide)]
    omega
  · rw [shaSP, BitVec.sub_sub, BitVec.sub_sub, show 448#64 + (304#64 + 96#64) = BitVec.ofNat 64 848 from rfl,
        apart 848 (by decide) (by decide)]
    omega
  · rw [shaSP, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub,
        show 448#64 + (304#64 + (96#64 + 640#64)) = BitVec.ofNat 64 1488 from rfl,
        apart 1488 (by decide) (by decide)]
    omega
  · rw [shaSP, BitVec.sub_sub, show (s.sp - (448#64 + 304#64)) + 64#64 = s.sp - BitVec.ofNat 64 688 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, apart 688 (by decide) (by decide)]
    omega
  · rw [shaSP, BitVec.sub_sub, show (s.sp - (448#64 + 304#64)) + 72#64 = s.sp - BitVec.ofNat 64 680 from by
          simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, apart 680 (by decide) (by decide)]
    omega
  · rw [shaDst, apart 288 (by decide) (by decide)]
    omega

set_option maxRecDepth 8192 in
private theorem expandPrefixOutside {windows : Bool} {s : Arm64.State}
    (desc : CallerDescriptorPlacement windows s)
    (entrySP : (publicKeyExpandEntry s).sp = s.sp - 288#64)
    (off : Nat) (size : off < 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 off
    (expandSHAEntry windows (publicKeyExpandEntry s)).mem.cells p = (publicKeyExpandEntry s).mem.cells p := by
  let entry := publicKeyExpandEntry s
  let p := s.sp - 96#64 + BitVec.ofNat 64 off
  have apart (n : Nat) (lo : 96 ≤ n) (hi : n ≤ 1504) := savedDistance s.sp off size n lo hi
  apply expandSHAEntry_keepsOutside windows entry desc.frame.aligned desc.frame.frameAligned desc.frame.write desc.header desc.payload p
  · rw [entrySP, BitVec.sub_sub, show 288#64 + 96#64 = BitVec.ofNat 64 384 from rfl, apart 384 (by decide) (by decide)]
    omega
  · rw [entrySP, BitVec.sub_sub, show 288#64 + 160#64 = BitVec.ofNat 64 448 from rfl, apart 448 (by decide) (by decide)]
    omega
  · rw [entrySP, BitVec.sub_sub, show (s.sp - (288#64 + 160#64)) + 24#64 = s.sp - BitVec.ofNat 64 424 from by
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl, apart 424 (by decide) (by decide)]
    omega

private theorem clampOutsideSaved (root : Word) (digest : Arm64.State)
    (dst : clampOutput digest = root - 288#64) (grant : ClampAccess digest)
    (off : Nat) (size : off < 96) :
    let p := root - 96#64 + BitVec.ofNat 64 off
    (runDecoded expandClamp digest).mem.cells p = digest.mem.cells p := by
  let p := root - 96#64 + BitVec.ofNat 64 off
  have apart (n : Nat) (lo : 96 ≤ n) (hi : n ≤ 1504) :
      (p - (root - BitVec.ofNat 64 n)).toNat = n - 96 + off := savedDistance root off size n lo hi
  have safeLo : p ≠ clampOutput digest := by
    intro same
    have neq := apart 288 (by decide) (by decide)
    rw [dst] at same
    rw [same, BitVec.sub_self, BitVec.toNat_zero] at neq
    omega
  have safeHi : p ≠ clampOutput digest + 31#64 := by
    intro same
    have neq := apart 257 (by decide) (by decide)
    rw [dst, show (root - 288#64) + 31#64 = root - BitVec.ofNat 64 257 from by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at same
    rw [same, BitVec.sub_self, BitVec.toNat_zero] at neq
    omega
  exact clamp_keepsOutside digest grant p safeLo safeHi

private theorem expandDigestShape (windows : Bool) (entry : Arm64.State) :
    expandDigest windows entry = wrapperReturned (expandSHAEntry windows entry) := rfl

attribute [local irreducible] expandDigest wrapperReturned

private theorem shaDigestMemOutside {windows : Bool} {base : Word} (entry : Arm64.State)
    (path : WrapperPlacement base (expandSHAEntry windows entry)) (addr : Word)
    (outside : SeedWrapperOutside (expandSHAEntry windows entry) addr) :
    (expandDigest windows entry).mem.cells addr = (expandSHAEntry windows entry).mem.cells addr :=
  (congrArg (fun t : Arm64.State => t.mem.cells addr) (expandDigestShape windows entry)).trans
    (seedWrapper_keepsOutside path addr outside)

private theorem clampMemShape (windows : Bool) (s : Arm64.State) :
    expandClamped windows s = runDecoded expandClamp (expandDigest windows s) := rfl

private theorem expandedMemShape (windows : Bool) (s : Arm64.State) :
    publicKeyExpanded windows s = expandReturned windows (publicKeyExpandEntry s) := rfl

attribute [local irreducible] publicKeyExpanded expandClamped expandReturned runDecoded

private theorem expandReturn_memory (windows : Bool) (s : Arm64.State)
    (frame : ExpandTailFrame s (expandClamped windows s)) :
    (expandReturned windows s).mem = (expandClamped windows s).mem :=
  (expand_abi windows s frame).memory

private theorem cells_sameOfState {s t : Arm64.State} (p : Word) (shape : s = t) :
    s.mem.cells p = t.mem.cells p :=
  congrArg (fun state : Arm64.State => state.mem.cells p) shape

private theorem expandClamp_cells (windows : Bool) (s : Arm64.State) (p : Word) :
    (expandClamped windows s).mem.cells p = (runDecoded expandClamp (expandDigest windows s)).mem.cells p :=
  cells_sameOfState p (clampMemShape windows s)

private theorem clamp_keepsAbove (windows : Bool) (s : Arm64.State) (root : Word)
    (clamp : ClampAccess (expandDigest windows s))
    (dst : clampOutput (expandDigest windows s) = root - 288#64)
    (off : Nat) (size : off < 96) :
    let p := root - 96#64 + BitVec.ofNat 64 off
    (expandClamped windows s).mem.cells p = (expandDigest windows s).mem.cells p :=
  (expandClamp_cells windows s (root - 96#64 + BitVec.ofNat 64 off)).trans
    (clampOutsideSaved root (expandDigest windows s) dst clamp off size)

private theorem restore_cells (windows : Bool) (s : Arm64.State)
    (frame : ExpandTailFrame s (expandClamped windows s)) (p : Word) :
    (expandReturned windows s).mem.cells p = (expandClamped windows s).mem.cells p :=
  congrArg (fun m : Arm64.Memory => m.cells p) (expandReturn_memory windows s frame)

set_option maxRecDepth 8192 in
private theorem expandTail_keepsAbove {windows : Bool} (entry : Arm64.State) (root : Word)
    (frame : ExpandTailFrame entry (expandClamped windows entry))
    (clamp : ClampAccess (expandDigest windows entry))
    (dst : clampOutput (expandDigest windows entry) = root - 288#64)
    (off : Nat) (size : off < 96) :
    let p := root - 96#64 + BitVec.ofNat 64 off
    (expandReturned windows entry).mem.cells p = (expandDigest windows entry).mem.cells p :=
  (restore_cells windows entry frame (root - 96#64 + BitVec.ofNat 64 off)).trans
    (clamp_keepsAbove windows entry root clamp dst off size)

private theorem callerSHA_keepsAbove {windows base s} (path : PublicKeyPlacement windows base s)
    (desc : CallerDescriptorPlacement windows s) (dst : (expandSHAEntry windows (publicKeyExpandEntry s)).readReg64 .x1 = s.sp - 288#64)
    (off : Nat) (size : off < 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 off
    (expandDigest windows (publicKeyExpandEntry s)).mem.cells p =
      (expandSHAEntry windows (publicKeyExpandEntry s)).mem.cells p := by
  let entry := publicKeyExpandEntry s
  let sha := expandSHAEntry windows entry
  let p := s.sp - 96#64 + BitVec.ofNat 64 off
  have shaSP : sha.sp = s.sp - 448#64 :=
    (expandArgumentStack windows entry).trans ((expandArgumentDescriptor windows entry).symm.trans desc.pointer)
  have outside : SeedWrapperOutside sha p := shaOutside shaSP dst off size
  exact shaDigestMemOutside entry path.expand.wrapper p outside

set_option maxRecDepth 8192 in
private theorem publicKey_expandPreservesSavedAt {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (desc : CallerDescriptorPlacement windows s)
    (data : ExpandData windows (publicKeyExpandEntry s) seed)
    (entrySP : (publicKeyExpandEntry s).sp = s.sp - 288#64)
    (entryDst : (publicKeyExpandEntry s).readReg64 .x0 = s.sp - 288#64)
    (off : Nat) (size : off < 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 off
    (publicKeyExpanded windows s).mem.cells p = (publicKeySaved s).mem.cells p := by
  let entry := publicKeyExpandEntry s
  let p := s.sp - 96#64 + BitVec.ofNat 64 off
  have tail := expandTail_keepsAbove entry s.sp path.expand.tailFrame data.clamp (data.clampDst.trans entryDst) off size
  have sha := callerSHA_keepsAbove path desc (data.nativeHashDst.trans entryDst) off size
  have front := expandPrefixOutside desc entrySP off size
  have args : entry.mem = (publicKeySaved s).mem := (publicKeyExpand_arguments s).2.2.2.2
  have ret : (publicKeyExpanded windows s).mem = (expandReturned windows entry).mem :=
    congrArg Arm64.State.mem (expandedMemShape windows s)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) ret).trans
    (tail.trans (sha.trans (front.trans (congrArg (fun m : Arm64.Memory => m.cells p) args))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem publicKey_expandPreservesSaved {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (desc : CallerDescriptorPlacement windows s)
    (data : ExpandData windows (publicKeyExpandEntry s) seed)
    (entrySP : (publicKeyExpandEntry s).sp = s.sp - 288#64)
    (entryDst : (publicKeyExpandEntry s).readReg64 .x0 = s.sp - 288#64)
    (i : Fin 12) (j : Fin 8) :
    let addr := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (publicKeyExpanded windows s).mem.cells addr = (publicKeySaved s).mem.cells addr := by
  have size : 8 * i.val + j.val < 96 := by have := i.isLt; have := j.isLt; omega
  have addr : s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have kept := publicKey_expandPreservesSavedAt path desc data entrySP entryDst _ size
  exact Eq.mpr (congrArg (fun p => (publicKeyExpanded windows s).mem.cells p = (publicKeySaved s).mem.cells p)
    addr) kept

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_bindTraceFromCaller {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (loadedSeed : CallerSeedLoaded s seed) (loadedIV : InitHashLoaded windows base s)
    (readSeed : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (loadedBase : BasePointLoaded s (base + 6160#64))
    (loadedCoefficient : fieldAt s (base + 5928#64) = linkedTwiceCoefficient)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem) :
    PublicKeyReferencePlacement windows base s seed ∧ PublicKeyTraceInvocation windows base s := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64 :=
    subAligned s.sp 96 (by omega) (by decide) (beq_iff_eq.mp aligned)
  have source := publicKey_seedHash_fromCaller path geometry aligned frameAligned read stable write readSeed scope
    loadedSeed loadedIV
  have desc := publicKey_descriptorPlacement path geometry aligned frameAligned read stable write
    readSeed scope loadedSeed
  have words i := publicKey_savedSlot_grants windows s available read stable write i
  have frame := publicKeySaved_effect s aligned frameAligned (fun i => (words i).2)
  have entry := publicKeyExpand_arguments s
  have entrySP : (publicKeyExpandEntry s).sp = s.sp - 288#64 := entry.2.2.2.1.trans frame.1
  have entryDst : (publicKeyExpandEntry s).readReg64 .x0 = s.sp - 288#64 := entry.2.1.trans frame.1
  have data := publicKey_expandData path geometry aligned frameAligned read stable write source
  have keeps := publicKey_expandPreservesSaved path desc.1 data entrySP entryDst
  obtain ⟨inputs, mul, mulABI, encoder⟩ := publicKey_bindOperands path source readBase loadedBase
    loadedCoefficient keeps geometry aligned read stable write scope
  have sLive := frame.2.2.2.symm.trans path.saveLive
  have caller : PublicKeyEntryCall windows base s :=
    ⟨path.entry, sLive, path.text, aligned, available, read, stable, write⟩
  exact ⟨inputs, ⟨caller, path, ⟨path.expand, desc.1.frame, desc.1.header, desc.1.payload⟩, mul, mulABI, encoder, inputs.saved⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scheduledResultAndABIFromCaller {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (loadedSeed : CallerSeedLoaded s seed) (loadedIV : InitHashLoaded windows base s)
    (readSeed : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (loadedBase : BasePointLoaded s (base + 6160#64))
    (loadedCoefficient : fieldAt s (base + 5928#64) = linkedTwiceCoefficient)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (env : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True)) :
    ∃ events out, LinkedReplay s events (publicKeyReturned windows base s) ∧
      LinkedSchedule env 0 s events out ∧
      fieldAt out (s.readReg64 .x1) = reference seed ∧ PublicKeyABI s out ∧
      ∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e) := by
  have bound := publicKey_bindTraceFromCaller path loadedSeed loadedIV readSeed readBase loadedBase loadedCoefficient
    geometry aligned read stable write scope
  exact publicKey_scheduledLocalResult path bound.1 geometry.outputValid scope env

end Crypto.Ed25519.PublicKey.ARM64
