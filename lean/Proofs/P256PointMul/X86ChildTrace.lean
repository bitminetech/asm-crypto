import Proofs.P256PointMul.X86Call
import Proofs.P256PointAdd.X86InvocationTrace
import Proofs.P256PointDouble.X86InvocationTrace

namespace Crypto.P256.PointAdd.X86_64

open X86
open EthLib.Cryptography.Secp256r1 (Montgomery)
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (scalar_access)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)

set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

theorem linked_trace_public {base : Val} {a b : Authority} {s t outA outB : Cpu}
    (c : Invocation base a s) (d : Invocation base b t) (same : SamePublic s t)
    (grantsA : ArithmeticGrants base a (List.finRange 43) (loadPoint s))
    (grantsB : ArithmeticGrants base b (List.finRange 43) (loadPoint t))
    (arithA : CallSequence base a (List.finRange 43) (loadPoint s) outA)
    (arithB : CallSequence base b (List.finRange 43) (loadPoint t) outB)
    (atOutputA : outA.rip = base + 1441#64) (atOutputB : outB.rip = base + 1441#64)
    (liveA : outA.ms = none) (liveB : outB.ms = none)
    (returnedA : (closeFrame (storePoint outA)).ms = none)
    (returnedB : (closeFrame (storePoint outB)).ms = none) :
    invocationTrace s outA = invocationTrace t outB := by
  obtain ⟨_, startA⟩ := prepare_invocation c
  obtain ⟨_, startB⟩ := prepare_invocation d
  have openA := open_frame_effect s c.live
  have openB := open_frame_effect t d.live
  have beginnings : s.rip = t.rip := c.pc.trans d.pc.symm
  have startingTrace : parentTrace (enter ++ setup) s = parentTrace (enter ++ setup) t := by
    apply parent_public wrapper_checked.1 beginnings openA.live openB.live
    rw [open_data s c.live, open_data t d.live, same.stack]
  have atInput : (openFrame s).rip = (openFrame t).rip := by rw [openA.pc, openB.pc, beginnings]
  have inputTrace : parentTrace copyInput (openFrame s) = parentTrace copyInput (openFrame t) := by
    apply parent_public wrapper_checked.2.1 atInput startA.copy.second.live startB.copy.second.live
    rw [copyInput, Crypto.Poly1305.X86_64.dataEvents_append, Crypto.Poly1305.X86_64.dataEvents_append]
    change (dataEvents copyFirst (openFrame s)).bind
        (fun x => (dataEvents copySecond (loadFirst s)).map (x ++ ·)) =
      (dataEvents copyFirst (openFrame t)).bind
        (fun x => (dataEvents copySecond (loadFirst t)).map (x ++ ·))
    have sameInput : inputRegion s = inputRegion t := by unfold inputRegion; rw [same.input]
    have sameSecond : secondRegion s = secondRegion t := by unfold secondRegion; rw [same.second]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    have one : dataEvents copyFirst (openFrame s) = dataEvents copyFirst (openFrame t) := by
      rw [← input_copy_shape, RCX.copy_data _ _ _ openA.live, RCX.copy_data _ _ _ openB.live,
        input_source s c.live, input_source t d.live, input_destination s c.live, input_destination t d.live,
        sameInput, sameStack]
    have two : dataEvents copySecond (loadFirst s) = dataEvents copySecond (loadFirst t) := by
      rw [← second_copy_shape, RCX.copy_data _ _ _ startA.copy.first.live, RCX.copy_data _ _ _ startB.copy.first.live,
        startA.copy.secondSource, startB.copy.secondSource, startA.copy.secondDestination,
        startB.copy.secondDestination, second_source s c.live, second_source t d.live,
        second_destination s c.live, second_destination t d.live, sameSecond, sameStack]
    rw [one, two]
  have publicFrame : PublicFrame (loadPoint s) (loadPoint t) :=
    ⟨by rw [startA.copy.second.pc, startB.copy.second.pc, startA.copy.first.pc, startB.copy.first.pc, atInput],
      startA.view.part.trans ((congrArg (· - 504#64) same.stack).trans startB.view.part.symm),
      startA.view.output.trans (same.output.trans startB.view.output.symm),
      startA.view.pool.trans startB.view.pool.symm, startA.view.curve.trans startB.view.curve.symm⟩
  have bodyTrace := arithmetic_trace_public publicFrame grantsA grantsB arithA arithB
  have geomA := output_geometry c startA.view arithA
  have geomB := output_geometry d startB.view arithB
  have storeA : RCX.Copied copyOut outA (storePoint outA) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) liveA geomA.validSource geomA.validDest geomA.apart
  have storeB : RCX.Copied copyOut outB (storePoint outB) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) liveB geomB.validSource geomB.validDest geomB.apart
  have outputTrace : parentTrace copyOutput outA = parentTrace copyOutput outB := by
    apply parent_public wrapper_checked.2.2.1 (atOutputA.trans atOutputB.symm) storeA.live storeB.live
    rw [← output_copy_shape, RCX.copy_data _ _ _ liveA, RCX.copy_data _ _ _ liveB,
      output_source startA.view arithA, output_source startB.view arithB,
      output_destination startA.view arithA, output_destination startB.view arithB]
    have sameOutput : outputBuffer s = outputBuffer t := by unfold outputBuffer; rw [same.output]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [sameOutput, sameStack]
  have returnPC : (storePoint outA).rip = (storePoint outB).rip := by rw [storeA.pc, storeB.pc, atOutputA, atOutputB]
  have returnSP : (storePoint outA).regs.get .rsp = (storePoint outB).regs.get .rsp :=
    (storeA.registers .rsp (by decide)).trans ((arithmetic_stack startA.view arithA).trans
      ((congrArg (· - 504#64) same.stack).trans
        ((storeB.registers .rsp (by decide)).trans (arithmetic_stack startB.view arithB)).symm))
  have returnTrace : parentTrace leave (storePoint outA) = parentTrace leave (storePoint outB) := by
    apply parent_public wrapper_checked.2.2.2 returnPC returnedA returnedB
    rw [close_data _ storeA.live, close_data _ storeB.live, returnSP]
  have transcript : invocationTrace s outA = invocationTrace t outB := by
    simp only [invocationTrace, startingTrace, inputTrace, bodyTrace, outputTrace, returnTrace]
  exact transcript

end Crypto.P256.PointAdd.X86_64

namespace Crypto.P256.PointDouble.X86_64

open X86
open EthLib.Cryptography.Secp256r1 (Montgomery)
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (scalar_access)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)

set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

theorem linked_trace_public {base : Val} {a b : Authority} {s t outA outB : Cpu}
    (c : Invocation base a s) (d : Invocation base b t) (same : SamePublic s t)
    (grantsA : ArithmeticGrants base a (List.finRange 34) (loadPoint s))
    (grantsB : ArithmeticGrants base b (List.finRange 34) (loadPoint t))
    (arithA : CallSequence base a (List.finRange 34) (loadPoint s) outA)
    (arithB : CallSequence base b (List.finRange 34) (loadPoint t) outB)
    (atOutputA : outA.rip = base + 1006#64) (atOutputB : outB.rip = base + 1006#64)
    (liveA : outA.ms = none) (liveB : outB.ms = none)
    (returnedA : (closeFrame (storePoint outA)).ms = none)
    (returnedB : (closeFrame (storePoint outB)).ms = none) :
    invocationTrace s outA = invocationTrace t outB := by
  obtain ⟨_, startA⟩ := prepare_invocation c
  obtain ⟨_, startB⟩ := prepare_invocation d
  have openA := open_frame_effect s c.live
  have openB := open_frame_effect t d.live
  have beginnings : s.rip = t.rip := c.pc.trans d.pc.symm
  have startingTrace : parentTrace (enter ++ setup) s = parentTrace (enter ++ setup) t := by
    apply parent_public wrapper_checked.1 beginnings openA.live openB.live
    rw [open_data s c.live, open_data t d.live, same.stack]
  have atInput : (openFrame s).rip = (openFrame t).rip := by rw [openA.pc, openB.pc, beginnings]
  have inputTrace : parentTrace copyInput (openFrame s) = parentTrace copyInput (openFrame t) := by
    apply parent_public wrapper_checked.2.1 atInput startA.copy.live startB.copy.live
    rw [← input_copy_shape, copy_data _ _ _ openA.live, copy_data _ _ _ openB.live,
      input_source s c.live, input_source t d.live, input_destination s c.live, input_destination t d.live]
    have sameInput : inputRegion s = inputRegion t := by unfold inputRegion; rw [same.input]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [sameInput, sameStack]
  have publicFrame : PublicFrame (loadPoint s) (loadPoint t) :=
    ⟨by rw [startA.copy.pc, startB.copy.pc, atInput],
      startA.view.part.trans ((congrArg (· - 344#64) same.stack).trans startB.view.part.symm),
      startA.view.output.trans (same.output.trans startB.view.output.symm),
      startA.view.pool.trans startB.view.pool.symm, startA.view.curve.trans startB.view.curve.symm⟩
  have bodyTrace := arithmetic_trace_public publicFrame grantsA grantsB arithA arithB
  have geomA := output_geometry c startA.view arithA
  have geomB := output_geometry d startB.view arithB
  have storeA : Copied copyOut outA (storePoint outA) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact copy_prefix _ _ _ (by decide) liveA geomA.validSource geomA.validDest geomA.apart
  have storeB : Copied copyOut outB (storePoint outB) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact copy_prefix _ _ _ (by decide) liveB geomB.validSource geomB.validDest geomB.apart
  have outputTrace : parentTrace copyOutput outA = parentTrace copyOutput outB := by
    apply parent_public wrapper_checked.2.2.1 (atOutputA.trans atOutputB.symm) storeA.live storeB.live
    rw [← output_copy_shape, copy_data _ _ _ liveA, copy_data _ _ _ liveB,
      output_source startA.view arithA, output_source startB.view arithB,
      output_destination startA.view arithA, output_destination startB.view arithB]
    have sameOutput : outputBuffer s = outputBuffer t := by unfold outputBuffer; rw [same.output]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [sameOutput, sameStack]
  have returnPC : (storePoint outA).rip = (storePoint outB).rip := by rw [storeA.pc, storeB.pc, atOutputA, atOutputB]
  have returnSP : (storePoint outA).regs.get .rsp = (storePoint outB).regs.get .rsp :=
    (storeA.registers .rsp (by decide)).trans ((arithmetic_stack startA.view arithA).trans
      ((congrArg (· - 344#64) same.stack).trans
        ((storeB.registers .rsp (by decide)).trans (arithmetic_stack startB.view arithB)).symm))
  have returnTrace : parentTrace leave (storePoint outA) = parentTrace leave (storePoint outB) := by
    apply parent_public wrapper_checked.2.2.2 returnPC returnedA returnedB
    rw [close_data _ storeA.live, close_data _ storeB.live, returnSP]
  have transcript : invocationTrace s outA = invocationTrace t outB := by
    simp only [invocationTrace, startingTrace, inputTrace, bodyTrace, outputTrace, returnTrace]
  exact transcript

end Crypto.P256.PointDouble.X86_64
