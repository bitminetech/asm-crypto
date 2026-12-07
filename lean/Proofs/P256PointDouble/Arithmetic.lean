import Reference.P256PointDouble
import Reference.P256ModMul
import Mathlib.Data.Int.ModEq

namespace Crypto.P256.PointDouble

open Crypto.P256.ModMul (radix referenceValue)
open EthLib.Cryptography.Secp256r1 (Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat_val value)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem coefficient_residue :
    coefficient.raw.val = 0xdc30061d04874834e5a220abf7212ed6acf005cd78843090d89cdf6229c4bddf := by
  decide +kernel

@[simp] theorem ofResidue_val (n : Nat) (bound : n < prime) :
    (ofResidue n bound).raw.val = n :=
  rawOfNat_val n (Nat.lt_trans bound (by decide +kernel))

@[simp] theorem add_residue (x y : Montgomery) :
    (Montgomery.add x y).raw.val = (x.raw.val + y.raw.val) % prime :=
  Montgomery.addRaw_val _ _ x.lt y.lt

@[simp] theorem sub_residue (x y : Montgomery) :
    (Montgomery.sub x y).raw.val = (x.raw.val + prime - y.raw.val) % prime := by
  change (Montgomery.subRaw x.raw y.raw).val = _
  rw [Montgomery.subRaw_val _ _ x.lt y.lt]
  have yBound : y.raw.val ≤ prime := Nat.le_of_lt y.lt
  rw [Nat.add_sub_assoc yBound]

private theorem reduced_mul {r p a b t m : Nat} {inverse : Int}
    (positive : p ≠ 0)
    (rows : r * t = a * b + m * p)
    (unit : (r : Int) * inverse ≡ 1 [ZMOD (p : Int)]) :
    t % p = (((a : Int) * (b : Int) * inverse) % (p : Int)).toNat := by
  have accum : (r : Int) * (t : Int) = (a : Int) * (b : Int) + (m : Int) * p := by
    exact_mod_cast rows
  have redc : (r : Int) * (t : Int) ≡ (a : Int) * (b : Int) [ZMOD (p : Int)] := by
    rw [accum, Int.add_mul_modulus_modEq_iff]
  have rem : (t : Int) ≡ (a : Int) * (b : Int) * inverse [ZMOD (p : Int)] := calc
    (t : Int) ≡ ((r : Int) * inverse) * (t : Int) [ZMOD (p : Int)] := by
      simpa only [one_mul] using (unit.mul_right (t : Int)).symm
    _ = ((r : Int) * (t : Int)) * inverse := by ac_rfl
    _ ≡ _ [ZMOD (p : Int)] := redc.mul_right inverse
  apply Int.ofNat_inj.mp
  have positiveInt : (p : Int) ≠ 0 := by exact_mod_cast positive
  rw [Int.natCast_mod, Int.toNat_of_nonneg (Int.emod_nonneg _ positiveInt)]
  exact rem

private theorem radix_unit : (radix : Int) * radix.gcdA prime ≡ 1 [ZMOD (prime : Int)] := by
  decide +kernel

@[simp] theorem mul_residue (x y : Montgomery) :
    (Montgomery.mul x y).raw.val = referenceValue prime x.raw.val y.raw.val := by
  obtain ⟨bound, m, eq⟩ := Montgomery.mulAcc_spec x.raw y.raw x.lt
  have primeNonzero : prime ≠ 0 := by decide +kernel
  have reduced := reduced_mul primeNonzero eq radix_unit
  have unfolded := congrArg (fun z : Montgomery => z.raw.val)
    (EthLib.Cryptography.Secp256r1.Montgomery.mul.eq_def x y)
  dsimp only at unfolded
  exact unfolded.trans ((Montgomery.reduceOnce_val _ bound).trans reduced)

end Crypto.P256.PointDouble
