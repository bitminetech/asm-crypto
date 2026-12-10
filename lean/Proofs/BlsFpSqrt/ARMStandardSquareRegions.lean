import Proofs.BlsFpSqrt.ARMStandardSquareAvailability
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.BlsFpMul.ARM64.StandardCall (fieldRegion stackRegion resultAddr leftAddr rightAddr)

theorem square_output_region {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    fieldRegion (resultAddr (squareEntry s)) = squareArea c.cpu := by
  unfold fieldRegion resultAddr
  rw [(square_pointers c pow).1]
  rfl

theorem square_left_region {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    fieldRegion (leftAddr (squareEntry s)) = candidateArea c.cpu := by
  unfold fieldRegion leftAddr
  rw [(square_pointers c pow).2.1]
  rfl

theorem square_right_region {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    fieldRegion (rightAddr (squareEntry s)) = candidateArea c.cpu := by
  unfold fieldRegion rightAddr
  rw [(square_pointers c pow).2.2]
  rfl

theorem square_stack_region {base : Address} (c : Invocation base) {s : State} (pow : Powered c s) :
    stackRegion (squareEntry s) = squareSpill c.cpu := by
  unfold stackRegion
  rw [square_frame c pow]
  rfl

theorem square_candidate_disjoint {base : Address} (c : Invocation base) :
    (candidateArea c.cpu).Disjoint (squareArea c.cpu) :=
  regionSlices_disjoint _ 944 48 992 48 c.stackValid (by decide) (by change 1040 ≤ stackBytes; decide)

theorem square_spill_candidate {base : Address} (c : Invocation base) :
    (squareSpill c.cpu).Disjoint (candidateArea c.cpu) :=
  regionSlices_disjoint _ 912 32 944 48 c.stackValid (by decide) (by change 992 ≤ stackBytes; decide)

theorem square_spill_output {base : Address} (c : Invocation base) :
    (squareSpill c.cpu).Disjoint (squareArea c.cpu) :=
  regionSlices_disjoint _ 912 32 992 48 c.stackValid (by decide) (by change 1040 ≤ stackBytes; decide)

theorem square_aligned {base : Address} (c : Invocation base) :
    (squareArea c.cpu).base.toNat % 8 = 0 := by
  rw [square_base]
  unfold squareAt
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]
  have h := candidate_word_aligned c
  change (candidateAt c.cpu).toNat % 8 = 0 at h
  rw [h]
  rfl
end Crypto.BlsFpSqrt.ARM64.Standard
