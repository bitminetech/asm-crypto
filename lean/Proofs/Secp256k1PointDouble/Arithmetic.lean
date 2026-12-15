import Reference.Secp256k1PointDouble
import Reference.P256ModMul
import Proofs.Secp256k1PointAffine.Arithmetic

namespace Crypto.Secp256k1.PointDouble

open Crypto.P256.ModMul (radix referenceValue)
open EthLib.Cryptography.Word64 (rawOfNat_val value)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem coefficient_residue :
    coefficient.raw.val = 0x1500005025 := by decide +kernel

@[simp] theorem ofResidue_val (n : Nat) (bound : n < prime) :
    (ofResidue n bound).raw.val = n :=
  rawOfNat_val n (Nat.lt_trans bound (by decide +kernel))

@[simp] theorem fromField_val (a : EthLib.Cryptography.Secp256k1.Fp) :
    (fromField a).raw.val = a.val := ofResidue_val _ a.isLt

@[simp] theorem add_residue (x y : Montgomery) :
    (Montgomery.add x y).raw.val = (x.raw.val + y.raw.val) % prime :=
  fromField_val _

@[simp] theorem sub_residue (x y : Montgomery) :
    (Montgomery.sub x y).raw.val = (x.raw.val + prime - y.raw.val) % prime := by
  rw [Montgomery.sub, fromField_val, Fin.val_sub]
  rw [Nat.add_sub_assoc (Nat.le_of_lt y.lt), Nat.add_comm x.raw.val]
  rfl

@[simp] theorem mul_residue (x y : Montgomery) :
    (Montgomery.mul x y).raw.val = referenceValue prime x.raw.val y.raw.val := by
  rw [Montgomery.mul, fromField_val]
  let inv : EthLib.Cryptography.Secp256k1.Fp :=
    EthLib.Cryptography.Fin.inverse ⟨(2^256) % prime, Nat.mod_lt _ (by decide)⟩
  have inverse : (inv.val : ZMod prime) = (radix.gcdA prime : ZMod prime) := by decide +kernel
  have cast : (referenceValue prime x.raw.val y.raw.val : ZMod prime) =
      (x.raw.val : ZMod prime) * (y.raw.val : ZMod prime) * (inv.val : ZMod prime) := by
    rw [inverse]
    let n : Int := (x.raw.val : Int) * (y.raw.val : Int) * radix.gcdA prime
    have positive : (prime : Int) ≠ 0 := by decide +kernel
    change ((n % (prime : Int)).toNat : ZMod prime) = _
    rw [← Int.cast_natCast (R := ZMod prime) ((n % (prime : Int)).toNat),
      Int.toNat_of_nonneg (Int.emod_nonneg n positive), ZMod.intCast_mod]
    simp only [n, Int.cast_mul, Int.cast_natCast]
  have result := congrArg ZMod.val cast
  rw [ZMod.val_natCast_of_lt (Crypto.Secp256k1.PointAffine.residue_bounded _ _),
    ← Nat.cast_mul, ← Nat.cast_mul, ZMod.val_natCast, Nat.mul_mod (x.raw.val * y.raw.val),
    Nat.mod_eq_of_lt inv.isLt] at result
  exact result.symm

end Crypto.Secp256k1.PointDouble
