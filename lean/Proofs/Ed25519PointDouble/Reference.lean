import Proofs.Ed25519PointDouble.Geometry
import Proofs.Ed25519PointEncode.Reference

namespace Crypto.Ed25519.PointDouble

open Crypto.Ed25519.PointEncode (PointBytes prime residue coordinate WellFormed fields)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.Ed25519.PublicKey (ExtendedPoint plus minus times square reduce)

def fromBytes (p : PointBytes) : Extended :=
  ⟨(residue p 0 : F), (residue p 1 : F), (residue p 2 : F), (residue p 3 : F)⟩

def fromNat (p : ExtendedPoint) : Extended :=
  ⟨(p.x : F), (p.y : F), (p.z : F), (p.t : F)⟩

private theorem cast_mod (n : Nat) : ((n % prime : Nat) : F) = (n : F) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _

private theorem cast_reduce (n : Nat) : (reduce n : F) = (n : F) := cast_mod n

private theorem cast_plus (a b : Nat) : (plus a b : F) = (a : F) + (b : F) := by
  rw [plus, cast_reduce, Nat.cast_add]

private theorem cast_times (a b : Nat) : (times a b : F) = (a : F) * (b : F) := by
  rw [times, cast_reduce, Nat.cast_mul]

private theorem cast_square (a : Nat) : (square a : F) = (a : F) ^ 2 := by
  rw [square, cast_times, pow_two]

private theorem cast_minus (a b : Nat) : (minus a b : F) = (a : F) - (b : F) := by
  rw [minus, cast_reduce, Nat.cast_sub, Nat.cast_add, cast_reduce, cast_reduce,
    show Crypto.X25519.Add.modulus = prime from rfl, ZMod.natCast_self, add_zero]
  have h : reduce b < prime := Nat.mod_lt _ (by decide)
  change reduce b ≤ reduce a + prime
  omega

theorem fromNat_double (p : ExtendedPoint) :
    fromNat (Crypto.Ed25519.PublicKey.double p) = (fromNat p).double := by
  unfold fromNat Crypto.Ed25519.PublicKey.double Extended.double
  dsimp only
  simp only [cast_times, cast_plus, cast_minus, cast_square]
  congr 1 <;> ring

theorem fromBytes_fields (p : PointBytes) : fromBytes p = fromNat (fields p).point := by
  unfold fromBytes fromNat fields Crypto.Ed25519.PublicKey.PointWords.point residue Crypto.Ed25519.PublicKey.residue
  dsimp only
  simp only [cast_mod, cast_reduce]

set_option maxHeartbeats 1500000 in
theorem cast_affine (p : PointBytes) (nz : (fromBytes p).z ≠ 0) :
    let q := Crypto.Ed25519.PointEncode.affine p
    ((q.1 : F), (q.2 : F)) = (fromBytes p).affine := by
  have inv : (fromBytes p).z ^ (prime - 2) = (fromBytes p).z⁻¹ := by
    have fermat := ZMod.pow_card_sub_one_eq_one nz
    rw [← show prime - 2 + 1 = prime - 1 by decide +kernel, pow_succ] at fermat
    simpa [one_div] using (eq_div_iff nz).mpr fermat
  dsimp [Crypto.Ed25519.PointEncode.affine, Extended.affine]
  simp only [cast_mod, Nat.cast_mul, Nat.cast_pow]
  rw [show (residue p 2 : F) = (fromBytes p).z from rfl, inv, div_eq_mul_inv, div_eq_mul_inv]
  rfl

set_option maxHeartbeats 2500000 in
theorem formed_iff (p : PointBytes) : WellFormed p ↔ (fromBytes p).WellFormed := by
  have hz : residue p 2 ≠ 0 ↔ (fromBytes p).z ≠ 0 := by
    change residue p 2 ≠ 0 ↔ (residue p 2 : F) ≠ 0
    have v : ((residue p 2 : Nat) : F).val = residue p 2 :=
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
    constructor
    · intro nz zero
      rw [zero, ZMod.val_zero] at v
      exact nz v.symm
    · intro nz zero
      apply nz
      simp [zero]
  unfold WellFormed Extended.WellFormed
  dsimp only
  rw [hz]
  refine and_congr_right (fun nz => ?_)
  let x := (Crypto.Ed25519.PointEncode.affine p).1
  let y := (Crypto.Ed25519.PointEncode.affine p).2
  have af := cast_affine p nz
  rw [← show _ = (fromBytes p).affine from af]
  change ((y ^ 2 + prime - x ^ 2 % prime) % prime =
      (1 + coefficientNat * x ^ 2 * y ^ 2) % prime ∧
      x * y % prime = residue p 3 * (residue p 2 ^ (prime - 2) % prime) % prime) ↔
    OnCurve (x : F) (y : F) ∧ (fromBytes p).x * (fromBytes p).y = (fromBytes p).z * (fromBytes p).t
  constructor
  · rintro ⟨curve, product⟩
    constructor
    · unfold OnCurve coefficient
      have cast := (ZMod.natCast_eq_natCast_iff (a := y ^ 2 + prime - x ^ 2 % prime)
        (b := 1 + coefficientNat * x ^ 2 * y ^ 2) (c := prime)).mpr curve
      rw [Nat.cast_sub (by have := Nat.mod_lt (x ^ 2) (show 0 < prime by decide); omega),
        Nat.cast_add, ZMod.natCast_self, add_zero, cast_mod] at cast
      push_cast at cast
      exact cast
    · have cast := (ZMod.natCast_eq_natCast_iff (a := x*y)
        (b := residue p 3 * (residue p 2 ^ (prime - 2) % prime)) (c := prime)).mpr product
      rw [Nat.cast_mul, Nat.cast_mul, cast_mod, Nat.cast_pow] at cast
      have affx := congrArg Prod.fst af
      have affy := congrArg Prod.snd af
      change (x : F) = (fromBytes p).x / (fromBytes p).z at affx
      change (y : F) = (fromBytes p).y / (fromBytes p).z at affy
      rw [affx, affy] at cast
      change ((fromBytes p).x / (fromBytes p).z) * ((fromBytes p).y / (fromBytes p).z) =
        (fromBytes p).t * (fromBytes p).z ^ (prime - 2) at cast
      have fermat := ZMod.pow_card_sub_one_eq_one nz
      field_simp [nz] at cast
      rw [show (fromBytes p).z ^ 2 * (fromBytes p).t * (fromBytes p).z ^ (prime - 2) =
          (fromBytes p).t * ((fromBytes p).z ^ (prime - 2) * (fromBytes p).z ^ 2) by ring,
        ← pow_add, show prime - 2 + 2 = prime - 1 + 1 by decide +kernel,
        pow_succ _ (prime - 1), fermat, one_mul, mul_comm (fromBytes p).t (fromBytes p).z] at cast
      exact cast
  · rintro ⟨curve, product⟩
    constructor
    · apply (ZMod.natCast_eq_natCast_iff _ _ prime).mp
      rw [Nat.cast_sub (by have := Nat.mod_lt (x ^ 2) (show 0 < prime by decide); omega),
        Nat.cast_add, ZMod.natCast_self, add_zero, cast_mod]
      push_cast
      exact curve
    · apply (ZMod.natCast_eq_natCast_iff _ _ prime).mp
      rw [Nat.cast_mul, Nat.cast_mul, cast_mod, Nat.cast_pow]
      have affx := congrArg Prod.fst af
      have affy := congrArg Prod.snd af
      change (x : F) = (fromBytes p).x / (fromBytes p).z at affx
      change (y : F) = (fromBytes p).y / (fromBytes p).z at affy
      rw [affx, affy]
      change ((fromBytes p).x / (fromBytes p).z) * ((fromBytes p).y / (fromBytes p).z) =
        (fromBytes p).t * (fromBytes p).z ^ (prime - 2)
      have fermat := ZMod.pow_card_sub_one_eq_one nz
      field_simp [nz]
      rw [show (fromBytes p).z ^ 2 * (fromBytes p).t * (fromBytes p).z ^ (prime - 2) =
          (fromBytes p).t * ((fromBytes p).z ^ (prime - 2) * (fromBytes p).z ^ 2) by ring,
        ← pow_add, show prime - 2 + 2 = prime - 1 + 1 by decide +kernel,
        pow_succ _ (prime - 1), fermat, one_mul, mul_comm (fromBytes p).t (fromBytes p).z]
      exact product

/-- The exact four reduced field values determine a valid extended point whose
normalization equals the independent affine Edwards doubling law. -/
theorem layout_result {p q : PointBytes} (entry : WellFormed p)
    (result : (fields q).point = Crypto.Ed25519.PublicKey.double (fields p).point) :
    WellFormed q ∧ (fromBytes q).affine = affineDouble (fromBytes p).affine.1 (fromBytes p).affine.2 := by
  have equality : fromBytes q = (fromBytes p).double := by
    rw [fromBytes_fields q, result, fromNat_double, fromBytes_fields p]
  have proved := (fromBytes p).double_result ((formed_iff p).mp entry)
  rw [← equality] at proved
  exact ⟨(formed_iff q).mpr proved.1, proved.2⟩

end Crypto.Ed25519.PointDouble
