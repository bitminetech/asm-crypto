import EthLib.Cryptography.Secp256r1.Montgomery
import EthLib.Base.ByteOrder

namespace Crypto.P256.PointAdd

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

/-- Renes–Costello–Batina Algorithm 4 for the homogeneous P-256
    projective curve with a = −3 over the pinned Montgomery field. -/
def reference (first second : Point Montgomery) : Point Montgomery :=
  let xx := first.x *ₘ second.x
  let yy := first.y *ₘ second.y
  let zz := first.z *ₘ second.z
  let xy := (first.x +ₘ first.y) *ₘ (second.x +ₘ second.y) -ₘ (xx +ₘ yy)
  let yz := (first.y +ₘ first.z) *ₘ (second.y +ₘ second.z) -ₘ (yy +ₘ zz)
  let xz := (first.x +ₘ first.z) *ₘ (second.x +ₘ second.z) -ₘ (xx +ₘ zz)
  let difference := xz -ₘ coefficient *ₘ zz
  let triple := difference +ₘ (difference +ₘ difference)
  let low := yy -ₘ triple
  let high := yy +ₘ triple
  let threeZZ := zz +ₘ zz +ₘ zz
  let other := coefficient *ₘ xz -ₘ threeZZ -ₘ xx
  let threeOther := (other +ₘ other) +ₘ other
  let scale := (xx +ₘ xx) +ₘ xx -ₘ threeZZ
  ⟨xy *ₘ high -ₘ yz *ₘ threeOther,
    high *ₘ low +ₘ scale *ₘ threeOther,
    yz *ₘ low +ₘ xy *ₘ scale⟩

/-- Serialize each canonical coordinate as exactly 32 little-endian bytes. -/
def encode (point : Point Montgomery) : Vector UInt8 96 :=
  toLE 32 point.x.raw.val ++ toLE 32 point.y.raw.val ++ toLE 32 point.z.raw.val

end Crypto.P256.PointAdd
