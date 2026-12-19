import Proofs.P256PointAdd.RISCVInvoke
import Proofs.P256PointLoad.RISCVTrace

namespace Crypto.P256.PointAdd.RISCV64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.PointLoad.RISCV64 (observations_public observations_core)
open Crypto.Poly1305.RISCV64 (Op observations callerEnter callerLeave checkFragment dataEvents)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : s.reg 10#5 = t.reg 10#5
  second : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5
  returnAddress : s.reg 1#5 = t.reg 1#5

private theorem fragment_public {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment image off ops = true) (pc : s.pc = t.pc)
    (same : dataEvents ops s = dataEvents ops t) :
    observations ops s = observations ops t := by
  simpa only [observations_core] using observations_public checked pc same

theorem execute_pair {base : Addr} (s t : CPU) (p₁ p₂ q₁ q₂ : Point Montgomery)
    (c : Invocation base s) (d : Invocation base t) (same : SamePublic s t)
    (a : pointAt s (s.reg 10#5) = residues p₁) (secondA : pointAt s (s.reg 11#5) = residues p₂)
    (b : pointAt t (t.reg 10#5) = residues q₁) (secondB : pointAt t (t.reg 11#5) = residues q₂)
    (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5) :
    ∃ doneS doneT events, Native base s events doneS ∧ Native base t events doneT ∧
      Result s doneS p₁ p₂ ∧ Result t doneT q₁ q₂ := by
  have linkT : t.reg 1#5 &&& ~~~(1#64) = t.reg 1#5 := by rw [← same.returnAddress]; exact link
  obtain ⟨outA, arithmeticA, exitA, runA, resultA⟩ := execute_invocation s p₁ p₂ c a secondA link
  obtain ⟨outB, arithmeticB, exitB, runB, resultB⟩ := execute_invocation t q₁ q₂ d b secondB linkT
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
  exact ⟨_, _, _, runA, trace.symm ▸ runB, resultA, resultB⟩

end Crypto.P256.PointAdd.RISCV64
