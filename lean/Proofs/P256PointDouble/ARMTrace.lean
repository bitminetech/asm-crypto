import Proofs.P256PointDouble.ARMArithmeticTrace
import Proofs.P256PointDouble.ARMPhaseTrace

namespace Crypto.P256.PointDouble.ARM64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

theorem transcript_public {base : BitVec 64} {s t : State} {left right}
    (cS : Invocation base s) (cT : Invocation base t) (same : SameEntry s t) (runS : Transcript base s left) (runT : Transcript base t right) :
    left = right := by
  obtain ⟨calculatedS, arithmeticS, sPhase, sTrace⟩ := runS
  obtain ⟨calculatedT, arithmeticT, tPhase, tTrace⟩ := runT
  have opening := opening_trace_public same cS cT
  have phasePC : (openFrame s).pc = (openFrame t).pc := sPhase.opening.pc.trans tPhase.opening.pc.symm
  have phaseSP : (openFrame s).sp = (openFrame t).sp := sPhase.opening.stack.trans
    ((congrArg (fun sp => sp - 384#64) same.stack).trans tPhase.opening.stack.symm)
  have phaseInput : (openFrame s).readReg64 .x0 = (openFrame t).readReg64 .x0 :=
    sPhase.opening.input.trans (same.input.trans tPhase.opening.input.symm)
  have copiedS : (copiedState s).status = .Running := sPhase.input.status.trans sPhase.opening.status
  have copiedT : (copiedState t).status = .Running := tPhase.input.status.trans tPhase.opening.status
  have copied := input_trace_public phasePC phaseSP phaseInput copiedS copiedT
  have initialPC : (copiedState s).pc = base + BitVec.ofNat 64 116 := by
    change (copiedState s).pc = _
    rw [sPhase.input.pc, sPhase.opening.pc, BitVec.add_assoc]
    rfl
  have cross : PublicFrame (copiedState s) (copiedState t) := by
    refine ⟨?_, sPhase.input.stack.trans (phaseSP.trans tPhase.input.stack.symm), ?_, ?_, ?_⟩
    · exact sPhase.input.pc.trans ((congrArg (fun pc => pc + 72#64) phasePC).trans tPhase.input.pc.symm)
    · exact sPhase.input.output.trans
        (sPhase.opening.output.trans (same.output.trans (tPhase.input.output.trans tPhase.opening.output).symm))
    · exact sPhase.input.coefficient.trans
        (sPhase.opening.coefficient.trans (tPhase.input.coefficient.trans tPhase.opening.coefficient).symm)
    · exact sPhase.input.modulus.trans
        (sPhase.opening.modulus.trans (tPhase.input.modulus.trans tPhase.opening.modulus).symm)
  have order : follows (List.finRange 34) 116 796 = true := by decide +kernel
  have arithmetic := arithmetic_trace_public (List.finRange 34) order initialPC cross sPhase.resources tPhase.resources
    sPhase.arithmetic tPhase.arithmetic
  have leftFrame := call_sequence_frame sPhase.arithmetic
  have rightFrame := call_sequence_frame tPhase.arithmetic
  have stored := output_trace_public (sPhase.outputPc.trans tPhase.outputPc.symm)
    (leftFrame.1.trans (cross.stack.trans rightFrame.1.symm))
    (leftFrame.2.1.trans (cross.output.trans rightFrame.2.1.symm)) sPhase.outputStatus tPhase.outputStatus
  rw [sTrace, tTrace, opening, copied, arithmetic, stored, same.stack, same.ret]

/-- Both linked executions agree on the retired PC, SP and address events
    when their public call parameters agree. The input points may differ. -/
theorem execute_pair {base : BitVec 64} {s t : State}
    (cS : Invocation base s) (cT : Invocation base t) (same : SameEntry s t)
    (a b : Point Montgomery)
    (valueS : readPoint s (inputBuffer s).base = residues a)
    (valueT : readPoint t (inputBuffer t).base = residues b) :
    ∃ outS outT events, LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧ Result s outS a ∧ Result t outT b ∧
      events.length ≤ 7841 := by
  obtain ⟨outS, eventsS, traceS, resultS, countS, formalS⟩ := execute_invocation s cS a valueS
  obtain ⟨outT, eventsT, traceT, resultT, _, formalT⟩ := execute_invocation t cT b valueT
  have paired := transcript_public cS cT same formalS formalT
  exact ⟨outS, outT, eventsS, traceS, paired.symm ▸ traceT, resultS, resultT, countS⟩

end Crypto.P256.PointDouble.ARM64
