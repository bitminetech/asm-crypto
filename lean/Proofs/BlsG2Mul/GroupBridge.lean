import Reference.BlsG2Mul
import Proofs.BlsG1Mul.GroupBridge
import EthLib.Cryptography.Proofs.Bls.Fp2

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul
open EthLib.Cryptography.Bls (Fp Fp2 G1 G2)
open Crypto.BlsG1Mul (accumulate accumulate_eq)

def twist : Fp2 := ⟨4,4⟩
abbrev Valid := G1.Law.Valid Fp2.embedding twist
noncomputable abbrev toPoint := G1.Law.toPoint Fp2.embedding twist

theorem two_ne : (2 : Fp2) ≠ 0 := by
  rw [Fp2.numeral_eq]
  intro h
  have bad := congrArg (fun v : Fp2 => v.c0.val) h
  change (Fp.ofNat 2).val = (0 : Fp).val at bad
  rw [Fp.val_ofNat, Fp.val_zero] at bad
  exact (by decide +kernel : 2 % Fp.modulus ≠ 0) bad

theorem round_valid (k bit : Nat) (p acc : G2)
    (hp : Valid p) (ha : Valid acc) : Valid (round k bit p acc) := by
  apply (G1.Law.valid_add Fp2.embedding twist two_ne) ((G1.Law.valid_double Fp2.embedding twist) ha)
  split
  · exact hp
  · exact (G1.Law.valid_zero Fp2.embedding twist)

theorem run_valid (k n : Nat) (p acc : G2)
    (hp : Valid p) (ha : Valid acc) : Valid (run k p n acc) := by
  induction n generalizing acc with
  | zero => exact ha
  | succ n ih => exact ih _ (round_valid k n p acc hp ha)

theorem round_toPoint (k bit : Nat) (p acc : G2)
    (hp : Valid p) (ha : Valid acc) :
    toPoint (round k bit p acc) =
      if k.testBit bit then toPoint acc + toPoint acc + toPoint p
      else toPoint acc + toPoint acc := by
  unfold toPoint round
  split
  · rw [(G1.Law.toPoint_add Fp2.embedding twist two_ne) ((G1.Law.valid_double Fp2.embedding twist) ha) hp, (G1.Law.toPoint_double Fp2.embedding twist) ha]
  · rw [(G1.Law.toPoint_add Fp2.embedding twist two_ne) ((G1.Law.valid_double Fp2.embedding twist) ha) (G1.Law.valid_zero Fp2.embedding twist), (G1.Law.toPoint_double Fp2.embedding twist) ha,
      (G1.Law.toPoint_zero Fp2.embedding twist), add_zero]

theorem run_toPoint (k n : Nat) (p acc : G2) (a : Nat)
    (hp : Valid p) (ha : Valid acc) (h : toPoint acc = a • toPoint p) :
    toPoint (run k p n acc) = accumulate k n a • toPoint p := by
  induction n generalizing acc a with
  | zero => exact h
  | succ n ih =>
    apply ih (round k n p acc) (2*a + if k.testBit n then 1 else 0)
      (round_valid k n p acc hp ha)
    rw [round_toPoint k n p acc hp ha, h]
    split <;> simp [add_nsmul, mul_nsmul, two_nsmul]

/-- The 256-round native algorithm denotes EthLib scalar multiplication for
    every 256-bit scalar and every nonsingular curve representative. -/
theorem reference_toPoint (k : Nat) (p : G2) (hp : Valid p) (hk : k < 2^256) :
    toPoint (reference k p) = toPoint (G1.mulNat p k) := by
  unfold reference
  have h := run_valid k 256 p G1.zero hp (G1.Law.valid_zero Fp2.embedding twist)
  have last : toPoint (G1.add (run k p 256 G1.zero) G1.zero) = toPoint (run k p 256 G1.zero) := by
    unfold toPoint
    rw [G1.Law.toPoint_add Fp2.embedding twist two_ne h (G1.Law.valid_zero _ _),
      G1.Law.toPoint_zero, add_zero]
  rw [last, run_toPoint k 256 p G1.zero 0 hp (G1.Law.valid_zero Fp2.embedding twist) (by simp [(G1.Law.toPoint_zero Fp2.embedding twist)]),
    accumulate_eq]
  unfold toPoint
  rw [(G1.Law.toPoint_mulNat Fp2.embedding twist two_ne) hp]
  simp only [zero_mul, zero_add]
  rw [Nat.mod_eq_of_lt hk]

/-- The two algorithms agree under EthLib projective equality for all valid points. -/
theorem reference_projective (k : Nat) (p : G2)
    (hp : Valid p) (hk : k < 2^256) :
    G1.projectiveEq (reference k p) (G1.mulNat p k) = true := by
  have hleft : Valid (reference k p) :=
    G1.Law.valid_add Fp2.embedding twist two_ne
      (run_valid k 256 p G1.zero hp (G1.Law.valid_zero _ _)) (G1.Law.valid_zero _ _)
  have hright : Valid (G1.mulNat p k) := (G1.Law.valid_mulNat Fp2.embedding twist two_ne) hp k
  apply (G1.Law.projectiveEq_eq_true_iff_toPoint_eq Fp2.embedding twist hleft hright).mpr
  exact reference_toPoint k p hp hk

#print axioms reference_projective
#print axioms reference_toPoint
end Crypto.BlsG2Mul
