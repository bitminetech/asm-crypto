import Proofs.Ed25519PointAdd.Geometry
import Proofs.Ed25519PointDouble.Reference

namespace Crypto.Ed25519.PointAdd


open PointDouble (F Extended fromNat fromBytes formed_iff fromBytes_fields coefficientNat)
open Crypto.Ed25519.PointEncode (PointBytes prime WellFormed fields)
open Crypto.Ed25519.PublicKey (ExtendedPoint plus minus times reduce)

private theorem cast_mod (n : Nat) : ((n % prime : Nat) : F) = (n : F) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _

private theorem cast_reduce (n : Nat) : (reduce n : F) = (n : F) := cast_mod n

private theorem cast_plus (a b : Nat) : (plus a b : F) = (a : F) + (b : F) := by
  rw [plus, cast_reduce, Nat.cast_add]

private theorem cast_times (a b : Nat) : (times a b : F) = (a : F) * (b : F) := by
  rw [times, cast_reduce, Nat.cast_mul]

private theorem cast_minus (a b : Nat) : (minus a b : F) = (a : F) - (b : F) := by
  rw [minus, cast_reduce, Nat.cast_sub, Nat.cast_add, cast_reduce, cast_reduce,
    show Crypto.X25519.Add.modulus = prime from rfl, ZMod.natCast_self, add_zero]
  have h : reduce b < prime := Nat.mod_lt _ (by decide)
  change reduce b ≤ reduce a + prime
  omega


theorem coefficient_correct : (Crypto.Ed25519.PublicKey.coefficient : F) = PointDouble.coefficient := by
  unfold PointDouble.coefficient
  rw [show Crypto.Ed25519.PublicKey.coefficient = coefficientNat by decide +kernel]

theorem fromNat_add (p q : ExtendedPoint) :
    fromNat (Crypto.Ed25519.PublicKey.add p q) = Extended.add (fromNat p) (fromNat q) := by
  unfold fromNat Crypto.Ed25519.PublicKey.add Extended.add
  dsimp only
  simp only [cast_times, cast_plus, cast_minus, coefficient_correct]
  congr 1 <;> ring

/-- The four reduced outputs are valid extended coordinates. Normalizing them
recovers the affine Edwards sum of the two admitted inputs. -/
theorem layout_result {p q r : PointBytes} (hp : WellFormed p) (hq : WellFormed q)
    (result : (fields r).point = Crypto.Ed25519.PublicKey.add (fields p).point (fields q).point) :
    WellFormed r ∧ (fromBytes r).affine =
      affineAdd (fromBytes p).affine.1 (fromBytes p).affine.2
        (fromBytes q).affine.1 (fromBytes q).affine.2 := by
  have eq : fromBytes r = Extended.add (fromBytes p) (fromBytes q) := by
    rw [fromBytes_fields r, result, fromNat_add, fromBytes_fields p, fromBytes_fields q]
  have proved := Extended.add_result (fromBytes p) (fromBytes q) ((formed_iff p).mp hp) ((formed_iff q).mp hq)
  rw [← eq] at proved
  exact ⟨(formed_iff r).mpr proved.1, proved.2⟩

end Crypto.Ed25519.PointAdd
