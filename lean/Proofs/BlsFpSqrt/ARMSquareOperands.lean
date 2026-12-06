import Proofs.BlsFpSqrt.ARMSquareEntry

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpMul.ARM64 (TableReads Operands digitReads offsets tableInput tableAddress frameAddress apart)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem admitted_words (m : Arm64.Memory) (base : Address)
    (reads : ∀ i : Fin 6, m.canRead (base + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    TableReads m base := by
  exact ⟨by simpa using reads 0, reads 1, reads 2, reads 3, reads 4, reads 5⟩

private theorem separated_regions (a b : Region) (validA : a.Valid) (validB : b.Valid)
    (separated : a.Disjoint b) : apart a.base a.bytes b.base b.bytes := by
  intro i inside
  apply caller_outside_delta a validA
  exact fun bad => separated _ ⟨bad, caller_region_contains_offset _ validB _ inside⟩

private theorem after_power_const {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    (p : Address) (constant : constantsMember base p) : s.mem.cells p = c.cpu.mem.cells p := by
  have out : ¬(frame c.cpu).Contains p := fun stack => c.constantsDisjoint p (.inr stack) constant
  exact (pow.frame p (fun hit => out (child_inside c hit)) (fun hit => out (candidate_inside c hit))).trans
    (frame_outside c p (fun hit => out (saved_inside c hit)))

private theorem square_modulus {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    tableInput (squareEntry s).mem (tableAddress (squareEntry s)) = Crypto.BlsFpNeg.modulusWords := by
  rw [square_table c pow, (square_entry s pow.pc).memory, ← c.modulusValue]
  apply Crypto.BlsFp2Mul.read_field_agree
  · have large := c.modulusValid
    change (modulusArea base).base.toNat + 56 ≤ 2 ^ 64 at large
    change (modulusArea base).base.toNat + 48 ≤ 2 ^ 64
    omega
  · intro p hit
    apply after_power_const c pow
    right; right
    change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 48 at hit
    change (modulusArea base).base.toNat ≤ p.toNat ∧ p.toNat < (modulusArea base).base.toNat + 56
    exact ⟨hit.1, by have := hit.2; omega⟩

private theorem square_inverse {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    (squareEntry s).mem.read64 (tableAddress (squareEntry s) + 48#64) =
      BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  rw [square_table c pow, (square_entry s pow.pc).memory, ← c.inverseValue]
  apply read64_eq_of_cells
  intro i
  apply after_power_const c pow
  right; right
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.modulusValid
  have hi := i.isLt
  change 48 + i.val < 56
  omega

private theorem stack_alignment {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    frameAddress (squareEntry s) &&& 15#64 = 0#64 := by
  rw [square_frame c pow, square_spill_base]
  have candidate := aligned_candidate c
  apply Crypto.BlsFpToBytes.ARM64.stack_aligned_sub
  · apply BitVec.eq_of_toNat_eq
    change (candidateAt c.cpu).toNat &&& (2 ^ 4 - 1) = 0
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  · decide

private theorem numbered (i : Fin 6) : 8 * i.val + 8 ≤ 48 := by
  have hi := i.isLt
  omega

theorem square_operands {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events (squareEntry s)) : Operands (squareEntry s) := by
  obtain ⟨dst, left, right⟩ := square_pointers c pow
  have claim := square_table c pow
  have spill := square_frame c pow
  have cv := (stack_subset c 944 48 (by decide)).1
  have sv := (stack_subset c 992 48 (by decide)).1
  have fv := (stack_subset c 912 32 (by decide)).1
  have readable (region : Region) (valid : region.Valid)
      (hold : ∀ p, region.Contains p → c.cpu.mem.canRead p 1 = true)
      (off : Nat) (fits : off + 8 ≤ region.bytes) :
      (squareEntry s).mem.canRead (region.base + BitVec.ofNat 64 off) 8 = true :=
    keep_readable walk _ _ (caller_region_read _ _ valid hold _ _ fits)
  have writable (region : Region) (valid : region.Valid)
      (hold : ∀ p, region.Contains p → c.cpu.mem.canWrite p 1 = true)
      (off : Nat) (fits : off + 8 ≤ region.bytes) :
      (squareEntry s).mem.canWrite (region.base + BitVec.ofNat 64 off) 8 = true :=
    keep_writable walk _ _ (caller_region_write _ _ valid hold _ _ fits)
  have candidateRead (i : Fin 6) :=
    readable (candidateArea c.cpu) cv (fun p hit => c.readStack p (candidate_inside c hit)) (8 * i.val) (numbered i)
  have modulusRead (i : Fin 6) :=
    readable (modulusArea base) c.modulusValid (fun p hit => c.readConstants p (.inr (.inr hit)))
      (8 * i.val) (by have := numbered i; change _ ≤ 56; omega)
  have tableApart : (squareSpill c.cpu).Disjoint (modulusArea base) :=
    fun p hit => c.constantsDisjoint p (.inr ((stack_subset c 912 32 (by decide)).2 _ hit.1)) (.inr (.inr hit.2))
  have savedApart : (squareSpill c.cpu).Disjoint (candidateArea c.cpu) :=
    regionSlices_disjoint _ 912 32 944 48 c.stackValid (by decide) (by change 992 ≤ stackBytes; decide)
  have destinationApart : (squareSpill c.cpu).Disjoint (squareArea c.cpu) :=
    regionSlices_disjoint _ 912 32 992 48 c.stackValid (by decide) (by change 1040 ≤ stackBytes; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, square_inverse c pow, square_modulus c pow, ?_,
    stack_alignment c pow, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [left]
    exact admitted_words _ _ candidateRead
  · intro off member
    rw [right]
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact candidateRead 0
    · exact candidateRead 1
    · exact candidateRead 2
    · exact candidateRead 3
    · exact candidateRead 4
    · exact candidateRead 5
  · rw [right, (square_entry s pow.pc).memory]
    change (readWords s.mem (candidateArea c.cpu).base).value < _
    rw [pow.value]
    exact fromFp_canonical _
  · rw [claim]
    exact admitted_words _ _ modulusRead
  · rw [claim]
    exact readable (modulusArea base) c.modulusValid (fun p hit => c.readConstants p (.inr (.inr hit))) 48 (by change 48 + 8 ≤ 56; decide)
  · intro i
    rw [dst, Nat.mul_comm]
    exact writable (squareArea c.cpu) sv
      (fun p hit => c.writeStack p ((stack_subset c 992 48 (by decide)).2 _ hit)) _ (numbered i)
  · intro i
    rw [spill]
    exact readable (squareSpill c.cpu) fv
      (fun p hit => c.readStack p ((stack_subset c 912 32 (by decide)).2 _ hit)) _ (by have := i.isLt; change _ ≤ 32; omega)
  · intro i
    rw [spill]
    exact writable (squareSpill c.cpu) fv
      (fun p hit => c.writeStack p ((stack_subset c 912 32 (by decide)).2 _ hit)) _ (by have := i.isLt; change _ ≤ 32; omega)
  · rw [spill, left]; exact separated_regions _ _ fv cv savedApart
  · rw [spill, right]; exact separated_regions _ _ fv cv savedApart
  · rw [spill, claim]; exact separated_regions _ _ fv c.modulusValid tableApart
  · rw [dst, spill]; exact separated_regions _ _ sv fv (fun p hits => destinationApart p ⟨hits.2, hits.1⟩)

end Crypto.BlsFpSqrt.ARM64
