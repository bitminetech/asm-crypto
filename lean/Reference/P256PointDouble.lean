import EthLib.Cryptography.Secp256r1.Montgomery
import EthLib.Base.ByteOrder

namespace Crypto.P256.PointDouble

open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
open EthLib.Cryptography.Word64 (rawOfNat rawOfNat_val)
open EthLib.Base.ByteOrder (ofLE toLE)

abbrev prime := Fp.modulus

local infixl:65 " +ₘ " => Montgomery.add
local infixl:65 " -ₘ " => Montgomery.sub
local infixl:70 " *ₘ " => Montgomery.mul

/-- Interpret a canonical residue in the imported P-256 Montgomery field. -/
def ofResidue (n : Nat) (bound : n < prime) : Montgomery :=
  ⟨rawOfNat n, by rw [rawOfNat_val n (Nat.lt_trans bound (by decide +kernel))]; exact bound⟩

/-- The curve coefficient in the representation used by the linked routine. -/
def coefficient : Montgomery :=
  Montgomery.ofFin 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

structure Point (α : Type) where
  x : α
  y : α
  z : α

/-- Renes–Costello–Batina Algorithm 6 in homogeneous projective coordinates,
    instantiated with EthLib's P-256 Montgomery field. -/
def reference (p : Point Montgomery) : Point Montgomery :=
  let xx := p.x *ₘ p.x
  let yy := p.y *ₘ p.y
  let zz := p.z *ₘ p.z
  let xy := p.x *ₘ p.y
  let xz := p.x *ₘ p.z
  let yz := p.y *ₘ p.z
  let difference := coefficient *ₘ zz -ₘ (xz +ₘ xz)
  let triple := difference +ₘ difference +ₘ difference
  let low := yy -ₘ triple
  let high := yy +ₘ triple
  let threeZZ := zz +ₘ (zz +ₘ zz)
  let other := coefficient *ₘ (xz +ₘ xz) -ₘ threeZZ -ₘ xx
  let threeOther := other +ₘ (other +ₘ other)
  let doubledYZ := yz +ₘ yz
  let finalProduct := doubledYZ *ₘ yy
  ⟨low *ₘ (xy +ₘ xy) -ₘ doubledYZ *ₘ threeOther,
    low *ₘ high +ₘ ((xx +ₘ xx) +ₘ xx -ₘ threeZZ) *ₘ threeOther,
    (finalProduct +ₘ finalProduct) +ₘ (finalProduct +ₘ finalProduct)⟩

/-- Serialize each canonical coordinate as exactly 32 little-endian bytes. -/
def encode (point : Point Montgomery) : Vector UInt8 96 :=
  toLE 32 point.x.raw.val ++ toLE 32 point.y.raw.val ++ toLE 32 point.z.raw.val

end Crypto.P256.PointDouble
