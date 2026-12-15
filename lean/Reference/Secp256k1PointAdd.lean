import Reference.Secp256k1PointAffine

namespace Crypto.Secp256k1.PointAdd

open EthLib.Cryptography.Secp256k1 (Fp)
open EthLib.Base.ByteOrder (toLE)

abbrev prime := Fp.modulus
abbrev Montgomery := Crypto.Secp256k1.PointAffine.Montgomery
abbrev ofResidue := Crypto.Secp256k1.PointAffine.ofResidue

def field (a : Montgomery) : Fp := ⟨a.raw.val, a.lt⟩
def fromField (a : Fp) : Montgomery := ofResidue a.val a.isLt

/-- Interpret the raw coefficients in EthLib's base field. A product removes
    exactly one factor of the Montgomery radix. -/
def Montgomery.mul (a b : Montgomery) : Montgomery :=
  fromField (field a * field b * EthLib.Cryptography.Fin.inverse (⟨(2^256) % prime, Nat.mod_lt _ (by decide)⟩ : Fp))
def Montgomery.add (a b : Montgomery) : Montgomery := fromField (field a + field b)
def Montgomery.sub (a b : Montgomery) : Montgomery := fromField (field a - field b)

def coefficient : Montgomery := fromField (21 * (⟨(2^256) % prime, Nat.mod_lt _ (by decide)⟩ : Fp))

local infixl:65 " +ₘ " => Montgomery.add
local infixl:65 " -ₘ " => Montgomery.sub
local infixl:70 " *ₘ " => Montgomery.mul

structure Point (α : Type) where
  x : α
  y : α
  z : α

/-- Renes–Costello–Batina Algorithm 7 on homogeneous triples over
    the pinned EthLib field, specialized to a = 0 and 3b = 21. -/
def reference (p q : Point Montgomery) : Point Montgomery :=
  let xx := p.x *ₘ q.x
  let yy := p.y *ₘ q.y
  let zz := p.z *ₘ q.z
  let xy := ((p.x +ₘ p.y) *ₘ (q.x +ₘ q.y)) -ₘ (xx +ₘ yy)
  let yz := ((p.y +ₘ p.z) *ₘ (q.y +ₘ q.z)) -ₘ (yy +ₘ zz)
  let xz := ((p.x +ₘ p.z) *ₘ (q.x +ₘ q.z)) -ₘ (xx +ₘ zz)
  let threeXX := (xx +ₘ xx) +ₘ xx
  let high := yy +ₘ (coefficient *ₘ zz)
  let low := yy -ₘ (coefficient *ₘ zz)
  let cross := coefficient *ₘ xz
  ⟨(xy *ₘ low) -ₘ (yz *ₘ cross), (low *ₘ high) +ₘ (cross *ₘ threeXX),
    (high *ₘ yz) +ₘ (threeXX *ₘ xy)⟩

/-- Serialize each canonical coordinate as exactly 32 little-endian bytes. -/
def encode (point : Point Montgomery) : Vector UInt8 96 :=
  toLE 32 point.x.raw.val ++ toLE 32 point.y.raw.val ++ toLE 32 point.z.raw.val

end Crypto.Secp256k1.PointAdd
