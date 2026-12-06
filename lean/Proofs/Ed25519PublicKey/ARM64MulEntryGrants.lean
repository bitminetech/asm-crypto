import Proofs.Ed25519PublicKey.ARM64CallerStack
import Proofs.Ed25519PublicKey.ARM64PublicKeyBindings
import Proofs.Ed25519PublicKey.ARM64LinkedGrants
import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry
import Proofs.Ed25519PublicKey.ARM64SnapshotGrants
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.Reference.SHA512Block (Word)

theorem subAligned (sp : Word) (n : Nat) (fits : n ≤ sp.toNat) (multiple : n % 16 = 0)
    (aligned : sp &&& 15#64 = 0#64) : (sp - BitVec.ofNat 64 n) &&& 15#64 = 0#64 := by
  have bound : n < 2^64 := Nat.lt_of_le_of_lt fits sp.isLt
  have asNat := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at asNat
  have raw : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have usable : BitVec.ofNat 64 n ≤ sp := BitVec.le_def.mpr (by rwa [raw])
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_sub_of_le usable, raw]
  change (sp.toNat - n) % 16 = 0
  change sp.toNat % 16 = 0 at asNat
  omega

attribute [local irreducible] publicKeyMultiplyEntry publicKeyExpanded

theorem mulEntry_stack {windows base s} (path : PublicKeyPlacement windows base s)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (publicKeyMultiplyEntry windows s).sp = s.sp - 288#64 := by
  have expanded : (publicKeyExpanded windows s).sp = (publicKeyExpandEntry s).sp := by
    unfold publicKeyExpanded
    exact (expand_abi windows (publicKeyExpandEntry s) path.expand.tailFrame).stack
  have args := publicKeyMultiply_arguments windows s
  exact args.2.2.2.2.1.trans (expanded.trans ((publicKeyExpand_arguments s).2.2.2.1.trans
    (publicKeySaved_effect s aligned frameAligned write).1))

set_option maxRecDepth 8192 in
theorem publicKey_mulFrameFromEntry {windows s} (path : LinkedPath s (publicKeyMultiplyEntry windows s))
    (mulSP : (publicKeyMultiplyEntry windows s).sp = s.sp - 288#64)
    (available : 1504 ≤ s.sp.toNat)
    (aligned : s.spAligned = true)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true) :
    SnapshotFrameGrant (publicKeyMultiplyEntry windows s) := by
  have incoming : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have savedSP : (publicKeyMultiplyEntry windows s).sp - 96#64 = s.sp - 384#64 := by
    rw [mulSP, BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [mulSP]
    exact beq_iff_eq.mpr (subAligned s.sp 288 (by omega) (by decide) incoming)
  · rw [savedSP]
    exact subAligned s.sp 384 (by omega) (by decide) incoming
  · intro i
    obtain ⟨events, trace⟩ := path
    have grant := (publicKey_stackGrants windows s available read stable write (1120 + 8 * i.val) 8
      (by have := i.isLt; omega)).2
    have allocationBase : (stackAllocation (armProfile windows) s.sp).base = s.sp - 1504#64 := by
      cases windows <;> rfl
    rw [savedSP]
    apply trace.keepsWritable
    rw [allocationBase, BitVec.ofNat_add, ← BitVec.add_assoc,
      show BitVec.ofNat 64 1120 = 1120#64 from rfl,
      show 1504#64 = 384#64 + 1120#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel] at grant
    exact grant

set_option maxRecDepth 8192 in
theorem publicKey_mulFrame {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true) :
    SnapshotFrameGrant (publicKeyMultiplyEntry windows s) := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s available read stable write i
  have mulSP := mulEntry_stack path aligned frameAligned (fun i => (grants i).2)
  exact publicKey_mulFrameFromEntry (publicKey_replays windows base s path).linkedMulEntry
    mulSP available aligned read stable write

private theorem pointersReadable (s : Arm64.State) (p : Word) (bytes : Nat)
    (grant : s.mem.canRead p bytes = true) : (mulPointers s).mem.canRead p bytes = true := by
  exact decoded_keepsReadable mulPointerCode (mulSaved s) p bytes (by decide +kernel)
    (decoded_keepsReadable mulSave s p bytes (by decide +kernel) grant)

private theorem pointersWritable (s : Arm64.State) (p : Word) (bytes : Nat)
    (grant : s.mem.canWrite p bytes = true) : (mulPointers s).mem.canWrite p bytes = true := by
  exact decoded_keepsWritable mulPointerCode (mulSaved s) p bytes (by decide +kernel)
    (decoded_keepsWritable mulSave s p bytes (by decide +kernel) grant)

theorem copyOffset (base : Nat) (i : Fin 4) (small : base + 128 ≤ 4096) :
    (BitVec.ofNat 12 (base + 32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (base + 32 * i.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide : 2^12 < 2^64))]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show base + 32 * i.val < 4096 by have := i.isLt; omega),
    Nat.mod_eq_of_lt (show base + 32 * i.val < 2^64 by have := i.isLt; omega)]

private theorem localPtrAsStack (sp : Word) :
    sp - 288#64 - 480#64 = sp - 1504#64 + 736#64 := by
  rw [BitVec.sub_sub, show 288#64 + 480#64 = 768#64 from rfl,
    show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem publicKey_mulInitialGrantsFromEntry {windows base s} (path : LinkedPath s (publicKeyMultiplyEntry windows s))
    (mulSP : (publicKeyMultiplyEntry windows s).sp = s.sp - 288#64)
    (expandedPC : (publicKeyExpanded windows s).pc = base + 48#64)
    (available : 1504 ≤ s.sp.toNat)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6128#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s)) :
    SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256 ∧
      MulNeutralGrant (publicKeyMultiplyEntry windows s) := by
  let entry := publicKeyMultiplyEntry windows s
  have stackBase : (stackAllocation (armProfile windows) s.sp).base = s.sp - 1504#64 := by
    cases windows <;> rfl
  have ptr := mulPointers_geometry entry frame
  have localPointer : (mulPointers entry).readReg64 .x15 =
      (stackAllocation (armProfile windows) s.sp).base + 736#64 := by
    rw [ptr.1, show entry.sp = s.sp - 288#64 from mulSP, stackBase]
    exact localPtrAsStack s.sp
  have args := publicKeyMultiply_arguments windows s
  have source : (mulPointers entry).readReg64 .x2 = base + 6128#64 := by
    rw [ptr.2.1, show entry.readReg64 .x2 = _ from args.2.2.1, expandedPC, BitVec.add_assoc]
    rfl
  obtain ⟨events, trace⟩ := path
  have copy : SnapshotSequenceGrant (mulPointers entry) .x2 256 := by
    apply snapshotSequence_grants _ _ _ (.inr rfl)
    · intro i k
      rw [snapshotSrc, source, show 32 * i.val = 0 + 32 * i.val by omega, copyOffset 0 i (by decide), Nat.zero_add]
      exact pointersReadable entry _ 8 (trace.keepsReadable _ 8 (readBase i k))
    · intro i k
      rw [snapshotDst, localPointer, copyOffset 256 i (by decide)]
      have grant := (publicKey_stackGrants windows s available read stable write
        (736 + (256 + 32 * i.val) + 8 * k.val) 8 (by have := i.isLt; have := k.isLt; omega)).2
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at grant
      exact pointersWritable entry _ 8 (trace.keepsWritable _ 8 grant)
  refine ⟨copy, ?_⟩
  intro j
  have saved := mulBaseSaved_geometry entry frame copy
  have savedPointer : (mulBaseSaved entry).readReg64 .x15 =
      (stackAllocation (armProfile windows) s.sp).base + 736#64 := by
    rw [saved.2.1, saved.1, show entry.sp = s.sp - 288#64 from mulSP, stackBase]
    exact localPtrAsStack s.sp
  rw [savedPointer]
  have captured : snapshotPrefix (mulPointers entry) .x2 256 4 = mulBaseSaved entry :=
    snapshotPrefix_code _ _ _ _
  rw [← captured]
  apply snapshotKeepsWritable
  apply pointersWritable
  apply trace.keepsWritable
  have grant := (publicKey_stackGrants windows s available read stable write
    (736 + 8 * j.val) 8 (by have := j.isLt; omega)).2
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at grant
  exact grant

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem publicKey_mulInitialGrants {windows base s} (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6128#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s)) :
    SnapshotSequenceGrant (mulPointers (publicKeyMultiplyEntry windows s)) .x2 256 ∧
      MulNeutralGrant (publicKeyMultiplyEntry windows s) := by
  have available : 1504 ≤ s.sp.toNat := by cases windows <;> exact geometry.available
  have grants i := publicKey_savedSlot_grants windows s available read stable write i
  have mulSP := mulEntry_stack path aligned frameAligned (fun i => (grants i).2)
  exact publicKey_mulInitialGrantsFromEntry (publicKey_replays windows base s path).linkedMulEntry
    mulSP path.expandedPC available read stable write readBase frame

end Crypto.Ed25519.PublicKey.ARM64
