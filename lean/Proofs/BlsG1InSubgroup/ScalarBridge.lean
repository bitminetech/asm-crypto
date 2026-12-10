import Proofs.BlsG1InSubgroup.JacobianAdd
import Proofs.BlsG1InSubgroup.ScalarOrder

namespace Crypto.BlsG1InSubgroup

open Crypto.BlsG1Add (add_on_curve)
open Crypto.BlsG1Double (onCurve double_on_curve)
open EthLib.Cryptography.Bls (Fp G1 blsX)
open scoped EthLib.Cryptography.Bls.Fp
open WeierstrassCurve.Jacobian

/-- The concrete high-bit-first chain, expressed using EthLib point operations. -/
def multiplyHigh (p : G1 Fp) (k : Nat) : G1 Fp :=
  if h : k = 0 then G1.zero else
    let acc := multiplyHigh p (k / 2)
    if k % 2 = 0 then acc.double else acc.double.add p
termination_by k
decreasing_by all_goals omega

theorem multiplyHigh_on_curve (p : G1 Fp) (hp : onCurve p) (k : Nat) :
    onCurve (multiplyHigh p k) := by
  unfold multiplyHigh
  split
  · exact .inl rfl
  · have valid := double_on_curve _ (multiplyHigh_on_curve p hp (k / 2))
    split
    · exact valid
    · exact add_on_curve _ _ valid hp
termination_by k
decreasing_by all_goals omega

theorem mulNat_on_curve (p : G1 Fp) (hp : onCurve p) (k : Nat) :
    onCurve (p.mulNat k) := by
  unfold G1.mulNat
  split
  · exact .inl rfl
  · have valid := mulNat_on_curve p.double (double_on_curve p hp) (k / 2)
    split
    · exact add_on_curve _ _ hp valid
    · exact valid
termination_by k
decreasing_by all_goals omega

theorem groupPoint_multiplyHigh (p : G1 Fp) (hp : onCurve p) (k : Nat) :
    groupPoint (multiplyHigh p k) (multiplyHigh_on_curve p hp k) = highFirst (groupPoint p hp) k := by
  by_cases zero : k = 0
  · subst k
    have z : (multiplyHigh p 0).z = 0 := by rw [multiplyHigh]; rfl
    rw [groupPoint_infinity _ z,highFirst]; rfl
  · by_cases even : k % 2 = 0
    · have h : multiplyHigh p k = (multiplyHigh p (k / 2)).double := by
        rw [multiplyHigh,dif_neg zero]
        simp [even]
      have v := multiplyHigh_on_curve p hp (k / 2)
      have target := double_on_curve _ v
      rw [highFirst,dif_neg zero,if_pos even]
      calc
        groupPoint (multiplyHigh p k) (multiplyHigh_on_curve p hp k) =
            groupPoint ((multiplyHigh p (k / 2)).double) target := groupPoint_congr _ _ h
        _ = _ := by rw [groupPoint_double _ v,groupPoint_multiplyHigh p hp (k / 2)]
    · have h : multiplyHigh p k = (multiplyHigh p (k / 2)).double.add p := by
        rw [multiplyHigh,dif_neg zero]
        simp [even]
      have v := multiplyHigh_on_curve p hp (k / 2)
      have target := add_on_curve _ _ (double_on_curve _ v) hp
      rw [highFirst,dif_neg zero,if_neg even]
      calc
        groupPoint (multiplyHigh p k) (multiplyHigh_on_curve p hp k) =
            groupPoint ((multiplyHigh p (k / 2)).double.add p) target := groupPoint_congr _ _ h
        _ = _ := by rw [groupPoint_add _ _ (double_on_curve _ v) hp,groupPoint_double _ v,groupPoint_multiplyHigh p hp (k / 2)]
termination_by k
decreasing_by all_goals omega

theorem groupPoint_mulNat (p : G1 Fp) (hp : onCurve p) (k : Nat) :
    groupPoint (p.mulNat k) (mulNat_on_curve p hp k) = lowFirst (groupPoint p hp) k := by
  by_cases zero : k = 0
  · subst k
    have z : (p.mulNat 0).z = 0 := by rw [G1.mulNat]; rfl
    rw [groupPoint_infinity _ z,lowFirst]; rfl
  · have vd := double_on_curve p hp
    have v := mulNat_on_curve p.double vd (k / 2)
    have next := groupPoint_mulNat p.double vd (k / 2)
    rw [groupPoint_double] at next
    rw [lowFirst,dif_neg zero]
    by_cases odd : k % 2 = 1
    · have form : p.mulNat k = p.add (p.double.mulNat (k / 2)) := by
        rw [G1.mulNat,if_neg zero,if_pos odd]
      rw [if_pos odd]
      exact (groupPoint_congr _ (add_on_curve _ _ hp v) form).trans (by rw [groupPoint_add _ _ hp v,next])
    · have form : p.mulNat k = p.double.mulNat (k / 2) := by
        rw [G1.mulNat,if_neg zero,if_neg odd]
      rw [if_neg odd]
      exact (groupPoint_congr _ v form).trans next
termination_by k
decreasing_by all_goals omega

theorem scalar_bridge (p : G1 Fp) (hp : onCurve p) (k : Nat) :
    groupPoint (multiplyHigh p k) (multiplyHigh_on_curve p hp k) =
      groupPoint (p.mulNat k) (mulNat_on_curve p hp k) := by
  rw [groupPoint_multiplyHigh p hp k,groupPoint_mulNat p hp k,scalar_order]

end Crypto.BlsG1InSubgroup
