import Reference.Secp256k1PointAdd
import Reference.Secp256k1PointDouble

namespace Crypto.Secp256k1.PointMul

open Crypto.Secp256k1.PointAdd (Montgomery)

abbrev Point := PointAdd.Point Montgomery

def infinity : Point :=
  ⟨PointAdd.ofResidue 0 (by decide +kernel),
    PointAdd.ofResidue (2^256 % PointAdd.prime) (Nat.mod_lt _ (by decide +kernel)),
    PointAdd.ofResidue 0 (by decide +kernel)⟩

def double (p : Point) : Point :=
  let q := PointDouble.reference ⟨p.x, p.y, p.z⟩
  ⟨q.x, q.y, q.z⟩

def round (scalar : Nat) (base : Point) (bit : Nat) (p : Point) : Point :=
  let doubled := double p
  if scalar.testBit bit then PointAdd.reference doubled base else doubled

/-- The fixed-width, high-bit-first homogeneous projective representation of
    scalar multiplication using the checked EthLib Montgomery operations. -/
def run (scalar : Nat) (base : Point) : Nat → Point → Point
  | 0, current => current
  | n + 1, current => run scalar base n (round scalar base n current)

def reference (scalar : Nat) (base : Point) : Point :=
  run scalar base 256 infinity

abbrev encode := PointAdd.encode

end Crypto.Secp256k1.PointMul
