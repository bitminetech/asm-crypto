import EthLib.Cryptography.Secp256r1.Montgomery
import EthLib.Base.ByteOrder

namespace Crypto.P256.PointAffine

open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat rawOfNat_val)
open EthLib.Base.ByteOrder (toLE)

abbrev prime := Fp.modulus

structure Point where
  x : Montgomery
  y : Montgomery
  z : Montgomery

def ofResidue (n : Nat) (bound : n < prime) : Montgomery :=
  ⟨rawOfNat n, by rw [rawOfNat_val n (Nat.lt_trans bound (by decide +kernel))]; exact bound⟩

/-- Convert the imported P-256 Montgomery coordinates to the affine pair,
    with EthLib's convention that the inverse of zero is zero. -/
def reference (p : Point) : Nat × Nat :=
  let inverse := Fp.inv (Montgomery.toFin p.z)
  ((Montgomery.toFin p.x * inverse).val, (Montgomery.toFin p.y * inverse).val)

def encode (xy : Nat × Nat) : Vector UInt8 64 :=
  toLE 32 xy.1 ++ toLE 32 xy.2

end Crypto.P256.PointAffine
