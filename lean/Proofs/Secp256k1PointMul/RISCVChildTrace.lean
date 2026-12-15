import Proofs.Secp256k1PointMul.RISCVChildView
import Proofs.Secp256k1PointAdd.RISCVInvocationTrace
import Proofs.Secp256k1PointDouble.RISCVInvocationTrace

namespace Crypto.Secp256k1.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.PointLoad.RISCV64 (observations_public observations_core)
open Crypto.Poly1305.RISCV64 (Op observations callerEnter callerLeave checkFragment dataEvents)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem fragment_public {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment image off ops = true) (pc : s.pc = t.pc)
    (same : dataEvents ops s = dataEvents ops t) :
    observations ops s = observations ops t := by
  simpa only [observations_core] using observations_public checked pc same

theorem linked_trace_public {base : Addr} {s t outA outB : CPU}
    (c : Invocation base s) (d : Invocation base t) (same : SamePublic s t)
    (arithmeticA : CallSequence base (List.finRange 18) (loadPoint s) outA)
    (arithmeticB : CallSequence base (List.finRange 18) (loadPoint t) outB)
    (exitA : outA.pc = base + 334#64) (exitB : outB.pc = base + 334#64) :
    invocationTrace s outA = invocationTrace t outB := by
  obtain ⟨_, _, _, _, startA⟩ := prepare_invocation c
  obtain ⟨_, _, _, _, startB⟩ := prepare_invocation d
  have begins : s.pc = t.pc := c.pc.trans d.pc.symm
  have pre : observations (callerEnter 288 ++ setup) s = observations (callerEnter 288 ++ setup) t := by
    apply fragment_public frame_checked.1 begins
    rw [open_data, open_data, same.stack]
  have copyPC : (openFrame s).pc = (openFrame t).pc := by
    rw [(open_frame_effect s).pc, (open_frame_effect t).pc, begins]
  have copyInTrace : observations inputCopies (openFrame s) = observations inputCopies (openFrame t) := by
    apply fragment_public frame_checked.2.1 copyPC
    rw [← input_copy_shape, copy_data, copy_data, input_source, input_source, input_destination, input_destination]
    have inputRegion : inputBuffer s = inputBuffer t := by unfold inputBuffer; rw [same.input]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [inputRegion, sameStack]
  have localPC : (loadPoint s).pc = (loadPoint t).pc := by
    rw [startA.inCopy.pc, startB.inCopy.pc, copyPC]
  have shared : PublicFrame (loadPoint s) (loadPoint t) :=
    ⟨localPC, startA.work.part.trans ((congrArg (· - 400#64) same.stack).trans startB.work.part.symm),
      startA.work.point.trans (same.output.trans startB.work.point.symm),
      startA.work.pool.trans startB.work.pool.symm, startA.work.curve.trans startB.work.curve.symm⟩
  have arithmetic := arithmetic_trace_public shared arithmeticA arithmeticB
  have copyOutTrace : observations outputCopies outA = observations outputCopies outB := by
    apply fragment_public frame_checked.2.2.1 (exitA.trans exitB.symm)
    rw [← output_copy_shape, copy_data, copy_data, output_source startA.work arithmeticA,
      output_source startB.work arithmeticB, output_destination startA.work arithmeticA,
      output_destination startB.work arithmeticB]
    have outputRegion : outputBuffer s = outputBuffer t := by unfold outputBuffer; rw [same.output]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [outputRegion, sameStack]
  have geometryA := output_geometry c startA.work arithmeticA
  have geometryB := output_geometry d startB.work arithmeticB
  have storedA := store_point_effect outA geometryA.validSource geometryA.validDest geometryA.apart
  have storedB := store_point_effect outB geometryB.validSource geometryB.validDest geometryB.apart
  have returnPC : (storePoint outA).pc = (storePoint outB).pc := by
    rw [storedA.pc, storedB.pc, exitA, exitB]
  have returnStack : (storePoint outA).reg 2#5 = (storePoint outB).reg 2#5 :=
    (storedA.registers 2 (by decide)).trans ((arithmetic_stack startA.work arithmeticA).trans
      ((congrArg (· - 400#64) same.stack).trans
        ((storedB.registers 2 (by decide)).trans (arithmetic_stack startB.work arithmeticB)).symm))
  have tailTrace : observations (callerLeave 288) (storePoint outA) =
      observations (callerLeave 288) (storePoint outB) := by
    apply fragment_public frame_checked.2.2.2 returnPC
    rw [close_data, close_data, returnStack]
  have trace : invocationTrace s outA = invocationTrace t outB := by
    simp only [invocationTrace, pre, copyInTrace, arithmetic, copyOutTrace, tailTrace]
  exact trace

end Crypto.Secp256k1.PointDouble.RISCV64

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.PointLoad.RISCV64 (observations_public observations_core)
open Crypto.Poly1305.RISCV64 (Op observations callerEnter callerLeave checkFragment dataEvents)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem fragment_public {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment image off ops = true) (pc : s.pc = t.pc)
    (same : dataEvents ops s = dataEvents ops t) :
    observations ops s = observations ops t := by
  simpa only [observations_core] using observations_public checked pc same

theorem linked_trace_public {base : Addr} {s t outA outB : CPU}
    (c : Invocation base s) (d : Invocation base t) (same : SamePublic s t)
    (arithmeticA : CallSequence base (List.finRange 33) (loadPoint s) outA)
    (arithmeticB : CallSequence base (List.finRange 33) (loadPoint t) outB)
    (exitA : outA.pc = base + 598#64) (exitB : outB.pc = base + 598#64) :
    invocationTrace s outA = invocationTrace t outB := by
  obtain ⟨_, _, _, _, startA⟩ := prepare_invocation c
  obtain ⟨_, _, _, _, startB⟩ := prepare_invocation d
  have begins : s.pc = t.pc := c.pc.trans d.pc.symm
  have pre : observations (enterCode ++ setup) s = observations (enterCode ++ setup) t := by
    apply fragment_public frame_checked.1 begins
    rw [open_data, open_data, same.stack]
  have copyPC : (openFrame s).pc = (openFrame t).pc := by
    rw [(open_frame_effect s).pc, (open_frame_effect t).pc, begins]
  have copyInTrace : observations inputCopies (openFrame s) = observations inputCopies (openFrame t) := by
    apply fragment_public frame_checked.2.1 copyPC
    rw [inputCopies, Crypto.Poly1305.RISCV64.dataEvents_append, Crypto.Poly1305.RISCV64.dataEvents_append]
    change dataEvents firstCopies (openFrame s) ++ dataEvents secondCopies (loadFirst s) =
      dataEvents firstCopies (openFrame t) ++ dataEvents secondCopies (loadFirst t)
    have inputRegion : inputBuffer s = inputBuffer t := by unfold inputBuffer; rw [same.input]
    have secondRegion : secondBuffer s = secondBuffer t := by unfold secondBuffer; rw [same.second]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    have one : dataEvents firstCopies (openFrame s) = dataEvents firstCopies (openFrame t) := by
      rw [← input_copy_shape, copy_data, copy_data, input_source, input_source, input_destination,
        input_destination, inputRegion, sameStack]
    have two : dataEvents secondCopies (loadFirst s) = dataEvents secondCopies (loadFirst t) := by
      rw [← second_copy_shape, copy_data, copy_data, startA.inCopy.secondSource, startB.inCopy.secondSource,
        startA.inCopy.secondDestination, startB.inCopy.secondDestination, second_source, second_source,
        second_destination, second_destination, secondRegion, sameStack]
    rw [one, two]
  have localPC : (loadPoint s).pc = (loadPoint t).pc := by
    rw [startA.inCopy.second.pc, startB.inCopy.second.pc, startA.inCopy.first.pc, startB.inCopy.first.pc, copyPC]
  have shared : PublicFrame (loadPoint s) (loadPoint t) :=
    ⟨localPC, startA.work.part.trans ((congrArg (· - 560#64) same.stack).trans startB.work.part.symm),
      startA.work.point.trans (same.output.trans startB.work.point.symm),
      startA.work.pool.trans startB.work.pool.symm, startA.work.curve.trans startB.work.curve.symm⟩
  have arithmetic := arithmetic_trace_public shared arithmeticA arithmeticB
  have copyOutTrace : observations outputCopies outA = observations outputCopies outB := by
    apply fragment_public frame_checked.2.2.1 (exitA.trans exitB.symm)
    rw [← output_copy_shape, copy_data, copy_data, output_source startA.work arithmeticA,
      output_source startB.work arithmeticB, output_destination startA.work arithmeticA,
      output_destination startB.work arithmeticB]
    have outputRegion : outputBuffer s = outputBuffer t := by unfold outputBuffer; rw [same.output]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [outputRegion, sameStack]
  have geometryA := output_geometry c startA.work arithmeticA
  have geometryB := output_geometry d startB.work arithmeticB
  have storedA := store_point_effect outA geometryA.validSource geometryA.validDest geometryA.apart
  have storedB := store_point_effect outB geometryB.validSource geometryB.validDest geometryB.apart
  have returnPC : (storePoint outA).pc = (storePoint outB).pc := by
    rw [storedA.pc, storedB.pc, exitA, exitB]
  have returnStack : (storePoint outA).reg 2#5 = (storePoint outB).reg 2#5 :=
    (storedA.registers 2 (by decide)).trans ((arithmetic_stack startA.work arithmeticA).trans
      ((congrArg (· - 560#64) same.stack).trans
        ((storedB.registers 2 (by decide)).trans (arithmetic_stack startB.work arithmeticB)).symm))
  have tailTrace : observations leaveCode (storePoint outA) =
      observations leaveCode (storePoint outB) := by
    apply fragment_public frame_checked.2.2.2 returnPC
    rw [close_data, close_data, returnStack]
  have trace : invocationTrace s outA = invocationTrace t outB := by
    simp only [invocationTrace, pre, copyInTrace, arithmetic, copyOutTrace, tailTrace]
  exact trace

end Crypto.Secp256k1.PointAdd.RISCV64
