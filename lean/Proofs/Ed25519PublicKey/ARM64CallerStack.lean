import Proofs.Ed25519PublicKey.ARM64ScheduledLocalResult
import Proofs.Ed25519PublicKey.ARM64PublicKeySave

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)

private theorem arm_stack (windows : Bool) (sp : BitVec 64) :
    stackAllocation (armProfile windows) sp = stackRegion sp 1504 := by
  cases windows <;> rfl

theorem publicKey_savedByte_in_stack (windows : Bool) (sp : BitVec 64)
    (available : 1504 ≤ sp.toNat) (i : Fin 12) (j : Fin 8) :
    (stackAllocation (armProfile windows) sp).Contains
      (sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [arm_stack]
  have valid := stackRegion_valid sp 1504 available
  apply regionSlice_inside _ 1408 96 valid (by change 1408 + 96 ≤ 1504; decide)
  have slice := stackRegion_slice sp 1504 1408 96 (by decide)
  have savedValid := regionSlice_valid _ 1408 96 valid (by change 1408 + 96 ≤ 1504; decide)
  rw [slice] at savedValid ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ savedValid _ (by change 8 * i.val + j.val < 96; omega)

private theorem readableBytes (m : Arm64.Memory) (start : BitVec 64) (bytes : Nat)
    (stable : ∀ j < bytes, m.isLazyFree (start + BitVec.ofNat 64 j) = false) :
    m.allNoLazyFree start bytes = true := by
  induction bytes generalizing start with
  | zero => rfl
  | succ n ih =>
    have first : m.isLazyFree start = false := by simpa using stable 0 (by omega)
    have rest : m.allNoLazyFree (start + 1#64) n = true := by
      apply ih
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stable (1 + j) (by omega)
    simp [Arm64.Memory.allNoLazyFree, first, rest]

theorem publicKey_stackGrants (windows : Bool) (s : Arm64.State)
    (available : 1504 ≤ s.sp.toNat)
    (readable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (writable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (off bytes : Nat) (fits : off + bytes ≤ 1504) :
    let start := (stackAllocation (armProfile windows) s.sp).base + BitVec.ofNat 64 off
    s.mem.canRead start bytes = true ∧ s.mem.canWrite start bytes = true := by
  dsimp only
  let allocation := stackAllocation (armProfile windows) s.sp
  have extent : allocation.Valid := by
    rw [show allocation = stackRegion s.sp 1504 from arm_stack windows s.sp]
    exact stackRegion_valid s.sp 1504 available
  have inside (j : Nat) (bound : j < bytes) :
      allocation.Contains (allocation.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset allocation extent
    change off + j < allocation.bytes
    rw [show allocation = stackRegion s.sp 1504 from arm_stack windows s.sp]
    exact (show off + j < 1504 by omega)
  constructor
  · rw [Arm64.Memory.canRead, Bool.and_eq_true]
    exact ⟨(allPerm_true_iff s.mem (·.r) _ bytes).mpr (fun j hj => readable _ (inside j hj)),
      readableBytes _ _ bytes (fun j hj => stable _ (inside j hj))⟩
  · exact (allPerm_true_iff s.mem (fun p => p.w && !p.x) _ bytes).mpr (fun j hj => writable _ (inside j hj))

theorem publicKey_savedSlot_grants (windows : Bool) (s : Arm64.State)
    (available : 1504 ≤ s.sp.toNat)
    (readable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (writable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true) (i : Fin 12) :
    let start := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
    s.mem.canRead start 8 = true ∧ s.mem.canWrite start 8 = true := by
  dsimp only
  constructor
  · rw [Arm64.Memory.canRead, Bool.and_eq_true]
    exact ⟨(allPerm_true_iff s.mem (·.r) _ 8).mpr
      (fun j hj => readable _ (publicKey_savedByte_in_stack windows s.sp available i ⟨j, hj⟩)),
      readableBytes _ _ 8 (fun j hj => stable _ (publicKey_savedByte_in_stack windows s.sp available i ⟨j, hj⟩))⟩
  · apply (allPerm_true_iff s.mem (fun p => p.w && !p.x) _ 8).mpr
    exact fun j hj => writable _ (publicKey_savedByte_in_stack windows s.sp available i ⟨j, hj⟩)

theorem publicKey_localBuffers_separated (sp : BitVec 64) (available : 1504 ≤ sp.toNat) :
    let scalar : Region := ⟨sp - 288#64, 32⟩
    let point : Region := ⟨sp - 224#64, 128⟩
    let saved : Region := ⟨sp - 96#64, 96⟩
    scalar.Disjoint point ∧ scalar.Disjoint saved ∧ point.Disjoint saved := by
  let allocation := stackRegion sp 1504
  have valid : allocation.Valid := stackRegion_valid sp 1504 available
  have scalar : regionSlice allocation 1216 32 = ⟨sp - 288#64, 32⟩ :=
    stackRegion_slice sp 1504 1216 32 (by decide)
  have point : regionSlice allocation 1280 128 = ⟨sp - 224#64, 128⟩ :=
    stackRegion_slice sp 1504 1280 128 (by decide)
  have saved : regionSlice allocation 1408 96 = ⟨sp - 96#64, 96⟩ :=
    stackRegion_slice sp 1504 1408 96 (by decide)
  dsimp only
  rw [← scalar, ← point, ← saved]
  exact ⟨regionSlices_disjoint allocation 1216 32 1280 128 valid (by decide)
      (by change 1280 + 128 ≤ 1504; decide),
    regionSlices_disjoint allocation 1216 32 1408 96 valid (by decide)
      (by change 1408 + 96 ≤ 1504; decide),
    regionSlices_disjoint allocation 1280 128 1408 96 valid (by decide)
      (by change 1408 + 96 ≤ 1504; decide)⟩

end Crypto.Ed25519.PublicKey.ARM64
