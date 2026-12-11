import EthLib.Base.ByteOrder

namespace Crypto.Ed25519.PointEncode

open EthLib.Base.ByteOrder (ofLE toLE)

abbrev Encoding := Vector UInt8 32
abbrev PointBytes := Vector UInt8 128

/-- RFC 8032 §5.1, pinned text SHA-256
ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3. -/
def prime : Nat := 2 ^ 255 - 19

/-- The four consecutive field elements of the portable extended-point layout. -/
def coordinate (p : PointBytes) (index : Fin 4) : Encoding :=
  Vector.ofFn fun i => p[index.val * 32 + i.val]'(by have := index.isLt; have := i.isLt; omega)

def residue (p : PointBytes) (index : Fin 4) : Nat :=
  ofLE (coordinate p index) % prime

/-- RFC 8032 §§5.1.1 and 5.1.4 normalize extended homogeneous coordinates. -/
def affine (p : PointBytes) : Nat × Nat :=
  let inverse := residue p 2 ^ (prime - 2) % prime
  (residue p 0 * inverse % prime, residue p 1 * inverse % prime)

/-- The entry domain of extended Edwards25519 points, including the neutral point. -/
def WellFormed (p : PointBytes) : Prop :=
  let (x, y) := affine p
  let d := 37095705934669439343138083508754565189542113879843219016388785533085940283555
  residue p 2 ≠ 0 ∧
    (y ^ 2 + prime - x ^ 2 % prime) % prime = (1 + d * x ^ 2 * y ^ 2) % prime ∧
    x * y % prime = (residue p 3 * (residue p 2 ^ (prime - 2) % prime)) % prime

/-- RFC 8032 §5.1.2. EthLib (784bccaf1632af158cbe8fd7c056137cfd6c47b8)
supplies the little-endian conversion. -/
def encodeAffine (x y : Nat) : Encoding :=
  toLE 32 (y + (x % 2) * 2 ^ 255)

def reference (p : PointBytes) : UInt64 × Encoding :=
  let (x, y) := affine p
  (0, encodeAffine x y)

end Crypto.Ed25519.PointEncode
