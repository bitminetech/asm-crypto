import EthLib.Cryptography.Secp256k1.Field
import EthLib.Cryptography.Word64
import EthLib.Cryptography.Inverse
import EthLib.Base.ByteOrder

namespace Crypto.Secp256k1.PointAffine

open EthLib.Cryptography.Secp256k1 (Fp)
open EthLib.Cryptography.Word64 (rawOfNat rawOfNat_val)
open EthLib.Base.ByteOrder (toLE)

abbrev prime := Fp.modulus
abbrev Montgomery := EthLib.Cryptography.Word64.Montgomery prime

structure Point where
  x : Montgomery
  y : Montgomery
  z : Montgomery

def ofResidue (n : Nat) (bound : n < prime) : Montgomery :=
  ⟨rawOfNat n, by rw [rawOfNat_val n (Nat.lt_trans bound (by decide +kernel))]; exact bound⟩

/-- The input uses homogeneous coordinates scaled by the Montgomery radix.
    Cancel the common scale by division in EthLib's secp256k1 field.
    EthLib's Euclidean inverse maps zero to zero, including points at infinity. -/
def reference (p : Point) : Nat × Nat :=
  let x : Fp := ⟨p.x.raw.val, p.x.lt⟩
  let y : Fp := ⟨p.y.raw.val, p.y.lt⟩
  let z : Fp := ⟨p.z.raw.val, p.z.lt⟩
  let inverse := EthLib.Cryptography.Fin.inverse z
  ((x * inverse).val, (y * inverse).val)

def encode (xy : Nat × Nat) : Vector UInt8 64 :=
  toLE 32 xy.1 ++ toLE 32 xy.2

end Crypto.Secp256k1.PointAffine
