import Proofs.P256PointLoad.ARMLoadCoordinates

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def initialKey (s : State) : Vector UInt8 65 := bytesAt s.mem (inputAt s).base

private theorem tag_byte (s : State) : (initialKey s)[0] = 4 ↔ validTag s := by
  rw [initialKey, tag_at]
  constructor
  · intro tag
    exact congrArg UInt8.toBitVec tag
  · intro tag
    unfold validTag at tag
    change UInt8.ofBitVec (s.mem.read8 (s.readReg64 .x0)) = 4
    rw [tag]
    rfl

theorem reference_at (s : State) :
    reference (initialKey s) =
      if validTag s ∧ coordinateValue .x s < prime ∧ coordinateValue .y s < prime ∧
          onCurve (coordinateValue .x s) (coordinateValue .y s) = true then
        some (fieldBytes (coordinateValue .x s) ++ fieldBytes (coordinateValue .y s) ++ fieldBytes 1)
      else none := by
  unfold reference
  rw [show coordinates (initialKey s) = _ from coordinates_values s]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, tag_byte, and_assoc]

def outputPoint (s : State) (address : BitVec 64) : Vector UInt8 96 :=
  let w := Crypto.P256.ModAdd.ARM64.readLimbs s.mem
  EthLib.Base.ByteOrder.toLE 32 (w address).value ++
    EthLib.Base.ByteOrder.toLE 32 (w (address + 32#64)).value ++
    EthLib.Base.ByteOrder.toLE 32 (w (address + 64#64)).value

theorem field_bytes (x : Nat) : EthLib.Base.ByteOrder.toLE 32 (montgomery x) = fieldBytes x := by
  have radix_value : Crypto.P256.ModMul.radix = 2 ^ 256 := by decide +kernel
  simp only [montgomery, radix_value, fieldBytes]

end Crypto.P256.PointLoad.ARM64
