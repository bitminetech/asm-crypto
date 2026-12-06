import Proofs.Ed25519PublicKey.PointArithmetic

namespace Crypto.Ed25519.PublicKey

open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Invert (exponent)
open EthLib.Base.ByteOrder (toLE)

def linkedBasePoint : PointWords :=
  ⟨toLE 32 15112221349535400772501151409588531511454012693041857206046113283949847762202,
   toLE 32 46316835694926478169428394003475163141307993866256225615783033603165251855960,
   toLE 32 1,
   toLE 32 46827403850823179245072216630277197565144205554125654976674165829533817101731⟩

def linkedTwiceCoefficient : FieldElement :=
  toLE 32 16295367250680780974490674513165176452449235426866156013048779062215315747161

def linkedExponent : FieldElement :=
  toLE 32 57896044618658097711785492504343953926634992332820282019728792003956564819947

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem linkedBasePoint_correct : linkedBasePoint.point = basePoint := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem linkedTwiceCoefficient_correct :
    linkedTwiceCoefficient = toLE 32 (plus coefficient coefficient) := by
  decide +kernel

theorem linkedExponent_correct : linkedExponent = toLE 32 exponent := by decide +kernel

end Crypto.Ed25519.PublicKey
