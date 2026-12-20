import Proofs.BlsFastAggregateVerifyCached.Sigma
import Proofs.BlsAggregateKeys.Agreement

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsG1InSubgroup
open Crypto.BlsG1Double (onCurve)
open Crypto.BlsG1Add (add_on_curve project polynomial selected_formula)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX BLSPubkey)
open scoped EthLib.Cryptography.Bls.Fp

local notation "β₁" => (G1.beta : Fp)
variable {p q : G1 Fp}

private theorem sigma_z (p : G1 Fp) : p.sigma.z = p.z := by cases p; rfl

theorem criterion (hp : onCurve p) : p.inSubgroup = true ↔
    groupPoint p.sigma (sigma_curve hp) = -(blsX • blsX • groupPoint p hp) := by
  by_cases zero : p.z = 0
  · have inf : p.isInfinity = true := Fp.isZero_iff.mpr zero
    have sig : p.sigma.z = 0 := (sigma_z p).trans zero
    simp [G1.inSubgroup,inf,groupPoint_infinity hp zero,groupPoint_infinity _ sig]
  · have a := mulNat_on_curve p hp blsX
    have b := mulNat_on_curve _ a blsX
    rw [G1.inSubgroup,if_neg (by rw [isInfinity_false zero];decide),
      comparison_classes (sigma_curve hp) (neg_on_curve b),
      groupPoint_neg b,groupPoint_mulNat _ a,groupPoint_mulNat _ hp,
      lowFirst_eq_smul,lowFirst_eq_smul]

theorem subgroup_add (hp : onCurve p) (hq : onCurve q)
    (a : p.inSubgroup = true) (b : q.inSubgroup = true) :
    (p.add q).inSubgroup = true := by
  have agree := (comparison_classes (sigma_curve (add_on_curve p q hp hq))
    (add_on_curve _ _ (sigma_curve hp) (sigma_curve hq))).mp (sigma_add_compare p q)
  rw [criterion (add_on_curve p q hp hq),agree,
    groupPoint_add _ _ (sigma_curve hp) (sigma_curve hq),groupPoint_add p q hp hq,
    (criterion hp).mp a,(criterion hq).mp b,nsmul_add,nsmul_add,neg_add]

theorem subgroup_same (hp : onCurve p) (hq : onCurve q)
    (same : p.projectiveEq q = true) (a : p.inSubgroup = true) : q.inSubgroup = true := by
  have eq := (comparison_classes hp hq).mp same
  have agree := (comparison_classes (sigma_curve hp) (sigma_curve hq)).mp
    ((sigma_equal p q).trans same)
  rw [criterion hq,← agree,← eq]
  exact (criterion hp).mp a

theorem validated {k : BLSPubkey} (h : G1.keyValidatePoint k = .ok p) :
    p.inSubgroup = true := by
  unfold G1.keyValidatePoint at h
  cases u : G1.uncompress k with
  | error e => rw [u] at h; cases h
  | ok q =>
    rw [u] at h
    change (if q.isInfinity then _ else _) = _ at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i yes
    have eq : q = p := Except.ok.inj h
    subst p
    simpa using yes

theorem loop_subgroup (ks : BlsAggregateKeys.Keys) (i : Nat)
    (hp : onCurve p) (a : p.inSubgroup = true) (out : BlsAggregateKeys.loop p i ks = .ok q) :
    onCurve q ∧ q.inSubgroup = true := by
  induction ks generalizing i p with
  | nil =>
    obtain rfl := Except.ok.inj out
    exact ⟨hp,a⟩
  | cons k ks ih =>
    rw [BlsAggregateKeys.loop] at out
    cases ok : G1.keyValidatePoint k with
    | error => rw [ok] at out; cases out
    | ok x =>
      rw [ok] at out
      have hx := (BlsAggregateKeys.valid_point k x ok).1
      exact ih (i+1) (add_on_curve p x hp hx) (subgroup_add hp hx a (validated ok)) out

theorem aggregate_subgroup (ks : BlsAggregateKeys.Keys) (out : BlsAggregateKeys.reference ks = .ok q) :
    onCurve q ∧ q.inSubgroup = true := by
  cases ks with
  | nil => rw [BlsAggregateKeys.reference_nil] at out; cases out
  | cons k ks =>
    rw [BlsAggregateKeys.reference_cons] at out
    exact loop_subgroup (k::ks) 0 (p := G1.zero) (.inl rfl) rfl out

#print axioms criterion
#print axioms subgroup_add
#print axioms subgroup_same
#print axioms validated
#print axioms loop_subgroup
#print axioms aggregate_subgroup

end Crypto.BlsFastAggregateVerifyCached
