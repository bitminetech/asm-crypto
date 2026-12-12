import Reference.Ed25519PointEncode
import EthLib.Cryptography.Proofs.PowMod

namespace Crypto.Ed25519.PointDecode

open PointEncode (Encoding PointBytes prime)
open EthLib.Base.ByteOrder (ofLE)

/-- RFC 8032 §5.1.3, pinned text SHA-256
ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3. -/
def y (encoding : Encoding) : Nat := ofLE encoding % 2 ^ 255

def sign (encoding : Encoding) : Nat := ofLE encoding / 2 ^ 255

def coefficient : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

def exponent : Nat := (prime - 5) / 8

def sqrtMinusOne : Nat := Nat.powMod 2 ((prime - 1) / 4) prime

def reduce (n : Nat) : Nat := n % prime

def neg (n : Nat) : Nat := reduce (prime - n)

/-- The RFC candidate with the combined inversion and square-root exponent.
`powMod` keeps intermediate values reduced. -/
def candidate (u v : Nat) : Nat :=
  reduce (u * v ^ 3 * Nat.powMod (reduce (u * v ^ 7)) exponent prime)

def unsignedRoot (u v : Nat) : Option Nat :=
  let x := candidate u v
  let w := reduce (v * x ^ 2)
  if w = u then some x
  else if w = neg u then some (reduce (x * sqrtMinusOne))
  else none

def selectSign (bit x : Nat) : Option Nat :=
  if x = 0 ∧ bit = 1 then none
  else if x % 2 = bit then some x
  else some (neg x)

def reference (encoding : Encoding) : Option (Nat × Nat) := do
  let ordinate := y encoding
  if ordinate ≥ prime then none else
    let u := reduce (ordinate ^ 2 + prime - 1)
    let v := reduce (coefficient * ordinate ^ 2 + 1)
    let x ← unsignedRoot u v
    let selected ← selectSign (sign encoding) x
    pure (selected, ordinate)

/-- Canonical affine coordinates and the extended coordinates of RFC §5.1.4.
The internal multiplier can return a folded representative for T. -/
def Represents (x y : Nat) (result : PointBytes) : Prop :=
  ofLE (PointEncode.coordinate result 0) = x ∧
    ofLE (PointEncode.coordinate result 1) = y ∧
    ofLE (PointEncode.coordinate result 2) = 1 ∧
    PointEncode.residue result 3 = reduce (x * y)

end Crypto.Ed25519.PointDecode
