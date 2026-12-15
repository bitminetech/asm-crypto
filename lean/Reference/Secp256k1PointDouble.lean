import Reference.Secp256k1PointAffine

namespace Crypto.Secp256k1.PointDouble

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

/-- Renes–Costello–Batina Algorithm 9 on the homogeneous triple, with
    3b = 21. All arithmetic is in the pinned secp256k1 field. -/
def reference (p : Point Montgomery) : Point Montgomery :=
  let yy := p.y *ₘ p.y
  let two := yy +ₘ yy
  let four := two +ₘ two
  let eight := four +ₘ four
  let bzz := coefficient *ₘ (p.z *ₘ p.z)
  let low := yy -ₘ ((bzz +ₘ bzz) +ₘ bzz)
  let x := low *ₘ (p.x *ₘ p.y)
  ⟨x +ₘ x, (bzz *ₘ eight) +ₘ (low *ₘ (yy +ₘ bzz)), (p.y *ₘ p.z) *ₘ eight⟩

/-- Serialize each canonical coordinate as exactly 32 little-endian bytes. -/
def encode (point : Point Montgomery) : Vector UInt8 96 :=
  toLE 32 point.x.raw.val ++ toLE 32 point.y.raw.val ++ toLE 32 point.z.raw.val

end Crypto.Secp256k1.PointDouble
