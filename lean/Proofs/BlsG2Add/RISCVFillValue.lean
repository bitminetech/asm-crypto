import Proofs.BlsG2Add.RISCVFillMemory
import Proofs.ARM64.ImportedPaddingFinish

set_option autoImplicit false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside write64_byte)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)

private theorem read_written (m : Memory) (p w : Addr) :
    (m.write64 p w).read64 p = w := by
  have eq : m.write64 p w = writeWords m p (fun _ => w) 1 := by simp [writeWords]
  rw [eq]
  simpa using writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

private theorem read_other (m : Memory) (p w : Addr) (i j : Nat) (valid : (pointRegion p).Valid)
    (left : i < 36) (right : j < 36) (apart : i ≠ j) :
    (m.write64 (p+BitVec.ofNat 64 (8 * i)) w).read64 (p+BitVec.ofNat 64 (8 * j)) =
      m.read64 (p+BitVec.ofNat 64 (8 * j)) := by
  have wi : 8 * i+8 ≤ (pointRegion p).bytes := by change _ ≤ 288; omega
  have wj : 8 * j+8 ≤ (pointRegion p).bytes := by change _ ≤ 288; omega
  have vi := slice_valid _ _ _ valid wi (by decide)
  have vj := slice_valid _ _ _ valid wj (by decide)
  apply read64_eq_of_cells
  intro k
  apply write64_cells_outside
  let target := p+BitVec.ofNat 64 (8 * j)+BitVec.ofNat 64 k.val
  have member : (slice (pointRegion p) (8 * j) 8).Contains target :=
    caller_region_contains_offset _ vj k.val k.isLt
  apply caller_outside_delta (slice (pointRegion p) (8 * i) 8) vi target
  intro found
  rcases lt_or_gt_of_ne apart with h | h
  · exact slices_disjoint _ (8 * i) 8 (8 * j) 8 valid (by omega) wj (by decide) (by decide) target ⟨found,member⟩
  · exact slices_disjoint _ (8 * j) 8 (8 * i) 8 valid (by omega) wi (by decide) (by decide) target ⟨member,found⟩

theorem pairStores_word (m : Memory) (p : Addr) (words : Nat → Addr)
    (valid : (pointRegion p).Valid) (i : Nat) (inside : i < 36) (n : Nat) (count : n ≤ 6) :
    (pairStores m p words n).read64 (p+BitVec.ofNat 64 (8 * i)) =
    if i < n then words i
    else if 12 ≤ i ∧ i < 12+n then words (i-12)
    else m.read64 (p+BitVec.ofNat 64 (8 * i)) := by
  induction n with
  | zero => simp [pairStores,show ¬(12 ≤ i ∧ i < 12 + 0) by omega]
  | succ n ih =>
    let prior := pairStores m p words n
    have addr : p+BitVec.ofNat 64 (8 * n)+96#64 = p+BitVec.ofNat 64 (8 * (12+n)) := by
      rw [BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add]
      congr 2
      omega
    change ((prior.write64 (p+BitVec.ofNat 64 (8 * n)) (words n)).write64
      (p+BitVec.ofNat 64 (8 * n)+96#64) (words n)).read64 (p+BitVec.ofNat 64 (8 * i)) = _
    rw [addr]
    by_cases second : i = 12+n
    · subst i
      rw [read_written,if_neg (by omega),if_pos (by omega),show 12+n-12 = n by omega]
    · rw [read_other _ _ _ _ _ valid (by omega) inside (Ne.symm second)]
      by_cases first : i = n
      · subst i
        rw [read_written,if_pos (by omega)]
      · rw [read_other _ _ _ _ _ valid (by omega) inside (Ne.symm first),ih (by omega)]
        by_cases a : i < n
        · rw [if_pos a,if_pos (by omega)]
        · rw [if_neg a,if_neg (show ¬i < n+1 by omega)]
          by_cases b : 12 ≤ i ∧ i < 12+n
          · rw [if_pos b,if_pos (by omega)]
          · rw [if_neg b,if_neg (show ¬(12 ≤ i ∧ i < 12+(n+1)) by omega)]

theorem filled_word (m : Memory) (dst : Addr) (words : Nat → Addr)
    (valid : (pointRegion dst).Valid) (i : Nat) (inside : i < 36) :
    (pairStores (writeWords m dst (fun _ => 0) 36) dst words 6).read64
      (dst+BitVec.ofNat 64 (8 * i)) =
    if i < 6 then words i else if 12 ≤ i ∧ i < 18 then words (i-12) else 0#64 := by
  rw [pairStores_word _ _ _ valid i inside 6 (by decide)]
  rw [writeWords_word _ _ _ _ i inside (by decide)]
  rfl

end Crypto.BlsG2Add.RISCV64
