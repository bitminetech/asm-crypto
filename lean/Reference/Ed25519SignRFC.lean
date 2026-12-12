import Reference.Ed25519HashRFC
import Proofs.Ed25519PublicKey.ReferenceBridge
import Reference.Ed25519ScalarAdd

namespace Crypto.Reference.Ed25519SignRFC

open Crypto.Ed25519
open EthLib.Base.ByteOrder (ofLE toLE)

abbrev Scalar := Vector UInt8 32
abbrev Signature := Vector UInt8 64

/-- Evaluate the scalar multiple by doubling and adding from the highest bit. -/
def binaryMultiple (point : PointMul.Affine) : Nat → Nat → PointMul.Affine
  | 0, _ => 0
  | steps + 1, n =>
    let half := binaryMultiple point steps (n / 2)
    let doubled := half + half
    if n % 2 = 1 then doubled + point else doubled

theorem binaryMultiple_eq (point : PointMul.Affine) (steps n : Nat) :
    binaryMultiple point steps n = (n % 2 ^ steps) • point := by
  induction steps generalizing n with
  | zero => simp [binaryMultiple, Nat.mod_one]
  | succ steps ih =>
    have low : n % 2 ^ (steps + 1) % 2 = n % 2 := by
      apply Nat.mod_mod_of_dvd
      rw [Nat.pow_succ, Nat.mul_comm]
      exact ⟨2 ^ steps, rfl⟩
    have high : n % 2 ^ (steps + 1) / 2 = n / 2 % 2 ^ steps := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have split := Nat.mod_add_div (n % 2 ^ (steps + 1)) 2
    rw [low, high] at split
    rw [binaryMultiple, ih]
    by_cases odd : n % 2 = 1
    · rw [if_pos odd, ← add_nsmul, ← succ_nsmul]
      congr 1
      omega
    · rw [if_neg odd, ← add_nsmul]
      congr 1
      omega

/-- The RFC 8032 §5.1.6 encoding of a scalar multiple of the Ed25519 base point. -/
def encodeMultiple (scalar : Scalar) : Scalar :=
  let base := PointMul.normalize PublicKey.basePointBytes PublicKey.basePointBytes_formed
  let point := binaryMultiple base 256 (ofLE scalar)
  PointEncode.encodeAffine point.x.val point.y.val

theorem encodeMultiple_group (scalar : Scalar) :
    let point := PointMul.reference scalar PublicKey.basePointBytes PublicKey.basePointBytes_formed
    encodeMultiple scalar = PointEncode.encodeAffine point.x.val point.y.val := by
  dsimp only [encodeMultiple]
  rw [binaryMultiple_eq, Nat.mod_eq_of_lt (PointMul.input_bound scalar)]
  rfl

/-- RFC 8032 §5.1.6, including the canonical little-endian encoding of S. -/
def reference (seed : Scalar) (message : ByteArray) : Nat × Signature :=
  let (a, noncePrefix) := Ed25519ExpandRFC.reference seed
  let publicKey := encodeMultiple a
  let r := ofLE (Ed25519HashRFC.reference ⟨noncePrefix.toArray⟩ message).2 % ScalarAdd.order
  let encodedR := encodeMultiple (toLE 32 r)
  let challengePrefix := (encodedR ++ publicKey).toArray
  let k := ofLE (Ed25519HashRFC.reference ⟨challengePrefix⟩ message).2 % ScalarAdd.order
  (0, encodedR ++ toLE 32 ((r + k * ofLE a) % ScalarAdd.order))

end Crypto.Reference.Ed25519SignRFC
