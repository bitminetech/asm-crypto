import Proofs.P256PointLoad.ARMFieldTiming
import Proofs.P256PointLoad.ARMReferenceView

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)

structure SamePublic {base : BitVec 64} (a b : Invocation base) : Prop where
  inputAddress : (inputAt a.cpu).base = (inputAt b.cpu).base
  outputAddress : (outputAt a.cpu).base = (outputAt b.cpu).base
  stack : a.cpu.sp = b.cpu.sp
  returnAddress : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  inputKey : initialKey a.cpu = initialKey b.cpu

theorem SamePublic.tag {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    validTag a.cpu ↔ validTag b.cpu := by
  have sameByte := congrArg (fun key : Vector UInt8 65 => key[0]) same.inputKey
  change (bytesAt a.cpu.mem (inputAt a.cpu).base)[0] = (bytesAt b.cpu.mem (inputAt b.cpu).base)[0] at sameByte
  rw [tag_at, tag_at] at sameByte
  unfold validTag
  change a.cpu.mem.read8 (inputAt a.cpu).base = 4#8 ↔ b.cpu.mem.read8 (inputAt b.cpu).base = 4#8
  have raw : a.cpu.mem.read8 (inputAt a.cpu).base = b.cpu.mem.read8 (inputAt b.cpu).base :=
    congrArg UInt8.toBitVec sameByte
  rw [raw]

theorem SamePublic.coordinate {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) (axis : Coordinate) :
    coordinateValue axis a.cpu = coordinateValue axis b.cpu := by
  have values := congrArg coordinates same.inputKey
  change coordinates (bytesAt a.cpu.mem (inputAt a.cpu).base) = coordinates (bytesAt b.cpu.mem (inputAt b.cpu).base) at values
  rw [coordinates_values, coordinates_values] at values
  cases axis
  · exact congrArg Prod.fst values
  · exact congrArg Prod.snd values

theorem SamePublic.curve {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    onCurve (coordinateValue .x a.cpu) (coordinateValue .y a.cpu) =
      onCurve (coordinateValue .x b.cpu) (coordinateValue .y b.cpu) := by
  rw [same.coordinate .x, same.coordinate .y]

theorem SamePublic.current_addresses {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Engine a s) (right : Engine b t) (counter : s.pc = t.pc) : PublicAddresses s t := by
  have stackAddr : (stackAt a.cpu).base = (stackAt b.cpu).base := by
    unfold stackAt
    rw [same.stack]
  exact ⟨counter, left.stack.trans (stackAddr.trans right.stack.symm),
    left.output.trans (same.outputAddress.trans right.output.symm),
    left.input.trans (same.inputAddress.trans right.input.symm), left.table.trans right.table.symm⟩

end Crypto.P256.PointLoad.ARM64
