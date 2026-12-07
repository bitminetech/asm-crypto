import Proofs.BlsFp2Sqrt.ARMFinal
import Proofs.BlsFp2Sqrt.ARMABI
import Proofs.BlsFp2Sqrt.ARMProloguePublic

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (readFp2)

def instructionBound : Nat := 700000

structure Result {base : Address} (c : Invocation base) (out : State) : Prop where
  value : ∀ value, reference (inputValue c.cpu) = some value →
    (readFp2 out.mem (outputArea c.cpu).base).values = value
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  returns : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  status : out.readReg64 .x0 = if accepted c.cpu then 0#64 else 10#64

private theorem final_result {base : Address} (c : Invocation base) {s out : State}
    (ready : Candidates c s) (output : OutputResult c s out) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu events out)
    (restored : ∃ tail, out = completed tail ∧ Returned c.cpu tail) : Result c out := by
  have abi : ModeledCPUABI c.cpu out := by
    obtain ⟨tail, eq, returned⟩ := restored
    subst out
    exact return_abi c path returned
  refine ⟨output.value, ?_, ?_, output.returned, abi, output.live, output.code⟩
  · intro failure p area
    exact (congrArg (fun m : Arm64.Memory => m.cells p) (output.failure failure)).trans
      (ready.next.context.outside p (fun inside => c.stackOutput p ⟨inside, area⟩))
  · intro p _ stack outputArea
    exact (output.frame p outputArea).trans (ready.next.context.outside p stack)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem whole_pair {base : Address} (c d : Invocation base) (same : SamePublic c d) :
    ∃ outS outT events, events.length ≤ instructionBound ∧
      LinkedExecution (imageAt base) c.cpu events outS ∧ LinkedExecution (imageAt base) d.cpu events outT ∧
      Result c outS ∧ Result d outT := by
  obtain ⟨enter, enterCount, enterS, enterT, firstS, firstT⟩ := start_pair c d same.layout
  obtain ⟨s, t, norm, normCount, normS, normT, doneS, doneT⟩ := norm_pair c d firstS firstT same.layout
  obtain ⟨u, v, delta, deltaCount, deltaS, deltaT, foundS, foundT⟩ := root_pair c d doneS doneT same.layout
  obtain ⟨x, y, imag, imagCount, mulS, mulT, readyS, readyT⟩ := imaginary_pair c d foundS foundT same.layout
  obtain ⟨outS, outT, final, finalCount, finalS, finalT, resultS, resultT, a, b, xa, xb, retS, retT⟩ :=
    finish_pair c d readyS readyT same
  have left := (((enterS.append normS).append deltaS).append mulS).append finalS
  have right := (((enterT.append normT).append deltaT).append mulT).append finalT
  have count : ((((enter ++ norm) ++ delta) ++ imag) ++ final).length ≤ instructionBound := by
    simp only [List.length_append, instructionBound]
    omega
  exact ⟨outS, outT, _, count, left, right,
    final_result c readyS resultS left ⟨a, xa, retS⟩,
    final_result d readyT resultT right ⟨b, xb, retT⟩⟩

end Crypto.BlsFp2Sqrt.ARM64
