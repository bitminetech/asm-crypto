import Proofs.BlsG2Mul.ARMSelectLoop

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (address_delta)

def sourceWord (m : Memory) (base point : BitVec 64) (bit : Bool) (i : Nat) : BitVec 64 :=
  m.read64 (if bit then point + offset i else base + offset i)

/-- Source bytes are beyond the already written destination prefix. This condition
    is discharged from the caller frame separation in the enclosing execution. -/
def SourceApart (base point : BitVec 64) : Prop :=
  ∀ n, n < 36 → ∀ j : Fin 8,
    8 * n ≤ ((point + offset n + BitVec.ofNat 64 j.val) - base).toNat

theorem sourceApart_of_disjoint (base point : BitVec 64)
    (dstValid : (Crypto.Baseline.Region.mk base 288).Valid)
    (srcValid : (Crypto.Baseline.Region.mk point 288).Valid)
    (disjoint : (Crypto.Baseline.Region.mk base 288).Disjoint
      (Crypto.Baseline.Region.mk point 288)) : SourceApart base point := by
  intro n hn j
  have within : 8 * n + j.val < 288 := by have := j.isLt; omega
  have inside := Crypto.ARM64.Imported.caller_region_contains_offset
    (Crypto.Baseline.Region.mk point 288) srcValid (8 * n + j.val) within
  have outside : ¬(Crypto.Baseline.Region.mk base 288).Contains
      (point + offset n + BitVec.ofNat 64 j.val) := by
    intro hit
    apply disjoint _ ⟨hit, ?_⟩
    simpa only [offset, BitVec.ofNat_add, BitVec.add_assoc] using inside
  have bound := Crypto.ARM64.Imported.caller_outside_delta
    (Crypto.Baseline.Region.mk base 288) dstValid _ outside
  change 288 ≤ (point + offset n + BitVec.ofNat 64 j.val - base).toNat at bound
  omega

private theorem freshDest (m : Memory) (base point : BitVec 64) (bit : Bool)
    (n : Nat) (hn : n < 36) :
    (writeWords m base (sourceWord m base point bit) n).read64 (base + offset n) =
      m.read64 (base + offset n) := by
  apply read64_eq_of_cells
  intro j
  apply writeWords_outside
  rw [offset, BitVec.add_assoc, ← BitVec.ofNat_add, address_delta,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
  omega

private theorem freshSource (m : Memory) (base point : BitVec 64) (bit : Bool)
    (n : Nat) (hn : n < 36) (apart : SourceApart base point) :
    (writeWords m base (sourceWord m base point bit) n).read64 (point + offset n) =
      m.read64 (point + offset n) := by
  apply read64_eq_of_cells
  intro j
  exact writeWords_outside _ _ _ _ _ (apart n hn j)

theorem selectedMemory_words (m : Memory) (base point : BitVec 64) (bit : Bool)
    (apart : SourceApart base point) (n : Nat) (hn : n ≤ 36) :
    selectedMemory m base point bit n = writeWords m base (sourceWord m base point bit) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < 36 := by omega
    simp only [selectedMemory, writeWords, ih (by omega)]
    have read : (writeWords m base (sourceWord m base point bit) n).read64
        (if bit then point + offset n else base + offset n) = sourceWord m base point bit n := by
      cases bit
      · exact freshDest m base point false n lt
      · exact freshSource m base point true n lt apart
    rw [read]
    rfl

theorem selectSteps_word (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset 0)
    (access : ∀ j, j < 36 →
      s.mem.canRead (s.readReg64 .x14 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x14 + offset j) 8 = true)
    (apart : SourceApart (s.readReg64 .x14) (s.readReg64 .x20)) (i : Fin 36) :
    (selectSteps s 36).mem.read64 (s.readReg64 .x14 + offset i.val) =
      sourceWord s.mem (s.readReg64 .x14) (s.readReg64 .x20) bit i.val := by
  have perm := selectSteps_access s bit hbit hc access
  rw [selectSteps_memory s bit hbit hc 36 (by decide) perm,
    selectedMemory_words _ _ _ _ apart 36 (by decide)]
  exact writeWords_word _ _ _ 36 i.val i.isLt (by decide)

#print axioms sourceApart_of_disjoint
#print axioms selectSteps_word
end Crypto.BlsG2Mul.ARM64
