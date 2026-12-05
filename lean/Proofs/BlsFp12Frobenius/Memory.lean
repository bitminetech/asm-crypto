import Proofs.BlsFp12Frobenius.Values
import Proofs.BlsFp12Mul.Memory

namespace Crypto.BlsFp12Frobenius

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul (fromFp2 toFp2 fromFp_toFp product)
open Crypto.BlsFp6Neg (fp2Region readFp2 readFp6 coefficientRegion fp2_bytes_agree)
open Crypto.BlsFp12Mul (whole element values)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)

def laneAddr (base : Word) (i : Fin 6) : Word := base + BitVec.ofNat 64 (96 * i.val)

theorem lane_valid {base : Word} (ok : (whole base).Valid) (i : Fin 6) :
    (fp2Region (laneAddr base i)).Valid :=
  slice_valid _ _ _ ok (by change 96 * i.val + 96 ≤ 576; omega) (by decide)

theorem lane_inside {base : Word} (ok : (whole base).Valid) (i : Fin 6) (p : Word) :
    (fp2Region (laneAddr base i)).Contains p → (whole base).Contains p :=
  slice_inside _ _ _ ok (by change 96 * i.val + 96 ≤ 576; omega) (by decide) p

theorem lanes_apart {base : Word} (ok : (whole base).Valid) {i j : Fin 6} (different : i ≠ j) :
    (fp2Region (laneAddr base i)).Disjoint (fp2Region (laneAddr base j)) := by
  have iFit : 96 * i.val + 96 ≤ 576 := by omega
  have jFit : 96 * j.val + 96 ≤ 576 := by omega
  have distinct : i.val ≠ j.val := fun h => different (Fin.ext h)
  rcases lt_or_gt_of_ne distinct with ij | ji
  · exact slices_disjoint _ _ _ _ _ ok (by omega) jFit (by decide) (by decide)
  · intro p h
    exact slices_disjoint _ _ _ _ _ ok (by omega) iFit (by decide) (by decide) p h.symm

theorem input_output_apart {output input : Word} (a : (whole input).Valid) (b : (whole output).Valid)
    (placement : output = input ∨ (whole output).Disjoint (whole input)) {i j : Fin 6} (different : i ≠ j) :
    (fp2Region (laneAddr output i)).Disjoint (fp2Region (laneAddr input j)) := by
  rcases placement with rfl | apart
  · exact lanes_apart a different
  · exact fun p h => apart p ⟨lane_inside b i p h.1, lane_inside a j p h.2⟩

theorem lane_value (m : Arm64.Memory) (base : Word) (i : Fin 6) :
    valueLane (values m base) i = (readFp2 m (laneAddr base i)).values := by
  fin_cases i <;>
    simp only [valueLane, values, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.Coefficients.values,
      coefficientRegion, BlsFp6Neg.coefficientOffset, laneAddr, BitVec.add_assoc, BitVec.add_zero]
  all_goals rfl

theorem decoded_pair (r : BlsFp2Add.Coefficients) (canonical : r.canonical) :
    fromFp2 (toFp2 (BlsFp6MulV.representative r.bytes)) = r.values := by
  unfold fromFp2 toFp2 BlsFp6MulV.representative
  simp only [BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values, BlsFpNeg.ofLE_words,
    fromFp_toFp, Nat.mod_eq_of_lt canonical.1, Nat.mod_eq_of_lt canonical.2]

theorem input_lane (m : Arm64.Memory) (base : Word) (i : Fin 6)
    (canonical : (readFp2 m (laneAddr base i)).canonical) :
    fromFp2 (fieldLane (Crypto.BlsFp12Mul.toFp12 (element m base)) i) =
      (readFp2 m (laneAddr base i)).values := by
  have h := decoded_pair _ canonical
  fin_cases i <;>
    simp only [fieldLane, Crypto.BlsFp12Mul.toFp12, Crypto.BlsFp6Mul.toFp6,
      element, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.Coefficients.bytes,
      coefficientRegion, BlsFp6Neg.coefficientOffset, laneAddr, BitVec.add_assoc, BitVec.add_zero] at h ⊢
  all_goals exact h

theorem output_reference {a m : Arm64.Memory} {input output : Word}
    (canonical : ∀ i, (readFp2 a (laneAddr input i)).canonical)
    (numeric : ∀ i, (readFp2 m (laneAddr output i)).values =
      product (conjugatePair (readFp2 a (laneAddr input i)).values) (table (degree i)).values) :
    values m output = reference (element a input) := by
  apply valueLane_injective
  intro i
  rw [lane_value, lane_reference, input_lane a input i (canonical i)]
  exact numeric i

structure LaneFlow (input output : Word) (stack : Region) (i : Fin 6)
    (before after : Arm64.Memory) : Prop where
  value : (readFp2 after (laneAddr output i)).values =
    product (conjugatePair (readFp2 before (laneAddr input i)).values) (table (degree i)).values
  frame : ∀ p, ¬ stack.Contains p → ¬ (fp2Region (laneAddr output i)).Contains p →
    after.cells p = before.cells p

structure Prefix (input output : Word) (stack : Region) (original curr : Arm64.Memory) (n : Nat) : Prop where
  earlier : ∀ i : Fin 6, i.val < n →
    (readFp2 curr (laneAddr output i)).values =
      product (conjugatePair (readFp2 original (laneAddr input i)).values) (table (degree i)).values
  future : ∀ i : Fin 6, n ≤ i.val →
    readFp2 curr (laneAddr input i) = readFp2 original (laneAddr input i)
  outside : ∀ p, ¬stack.Contains p → ¬(whole output).Contains p →
    curr.cells p = original.cells p

theorem Prefix.start {input output : Word} {stack : Region} {original : Arm64.Memory} :
    Prefix input output stack original original 0 :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Prefix.advance {input output : Word} {stack : Region} {original before after : Arm64.Memory}
    {i : Fin 6} (prior : Prefix input output stack original before i.val)
    (step : LaneFlow input output stack i before after)
    (inputFit : (whole input).Valid) (outputFit : (whole output).Valid)
    (placement : output = input ∨ (whole output).Disjoint (whole input))
    (noInputStack : stack.Disjoint (whole input)) (noOutputStack : stack.Disjoint (whole output)) :
    Prefix input output stack original after (i.val + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j earlier
    by_cases equal : j = i
    · subst j
      rw [step.value, prior.future i (Nat.le_refl _)]
    · have kept : readFp2 after (laneAddr output j) = readFp2 before (laneAddr output j) := by
        apply fp2_bytes_agree _ _ (lane_valid outputFit j)
        intro p inside
        exact step.frame p (fun hit => noOutputStack p ⟨hit, lane_inside outputFit j p inside⟩)
          (fun hit => lanes_apart outputFit (Ne.symm equal) p ⟨hit, inside⟩)
      rw [kept]
      exact prior.earlier j (by have := fun h => equal (Fin.ext h); omega)
  · intro j future
    have apart : i ≠ j := by intro h; subst j; omega
    have kept : readFp2 after (laneAddr input j) = readFp2 before (laneAddr input j) := by
      apply fp2_bytes_agree _ _ (lane_valid inputFit j)
      intro p inside
      exact step.frame p (fun hit => noInputStack p ⟨hit, lane_inside inputFit j p inside⟩)
        (fun hit => input_output_apart inputFit outputFit placement apart p ⟨hit, inside⟩)
    exact kept.trans (prior.future j (by omega))
  · intro p stackAway outputAway
    exact (step.frame p stackAway (fun hit => outputAway (lane_inside outputFit i p hit))).trans
      (prior.outside p stackAway outputAway)

theorem Prefix.reference {input output : Word} {stack : Region} {original after : Arm64.Memory}
    (done : Prefix input output stack original after 6)
    (canonical : ∀ i, (readFp2 original (laneAddr input i)).canonical) :
    values after output = reference (element original input) :=
  output_reference canonical (fun i => done.earlier i i.isLt)

end Crypto.BlsFp12Frobenius
