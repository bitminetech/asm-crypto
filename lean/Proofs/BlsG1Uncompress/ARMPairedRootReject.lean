import Proofs.BlsG1Uncompress.ARMPairedThroughRoot
import Proofs.BlsG1Uncompress.ARMExit
import Proofs.BlsG1Uncompress.ARMRejectHeader
import Proofs.BlsG1Uncompress.ARMStatusBranch

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.ChaCha20.ARM64 (execute)

def rootFailureEvents (base : Address) (origin : State) : List InstructionObservation :=
  statusObservation .sqrt base (workingStack origin) 10#64 ::
    returnEvents (base + BitVec.ofNat 64 ExitLane.failure.offset) (workingStack origin) (origin.readReg64 .lr)

private theorem reject_after_root {base : Address} (c : Invocation base) {pre : State} {x : FieldElement}
    (root : ThroughRoot base c.cpu pre x) (invalid : rootReference x = none) :
    ∃ out, LinkedExecution (imageAt base) pre (rootFailureEvents base c.cpu) out ∧ RejectedHeader c out := by
  have status : pre.readReg64 .x0 = 10#64 := by rw [root.status, invalid]; rfl
  let exit := execute StatusSite.sqrt.branch pre
  have branch := test_status .sqrt root.cursor root.context
  have failure : Cursor base c.cpu exit ExitLane.failure.offset := by
    have correct := branch.2.1
    rw [status] at correct
    exact correct
  have context := root.context.advance branch.1
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2)
  have kept (p) (held : (saveArea c.cpu).Contains p) :
      exit.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2).trans (root.saved p held)
  obtain ⟨finishRun, result⟩ := exit_call_traced c .failure failure context kept
  have tested := branch.1
  rw [status_observation .sqrt root.cursor root.context, status] at tested
  rw [failure.pc, failure.stack] at finishRun
  refine ⟨_, tested.append finishRun, ⟨result.value, result.pc, result.stack, result.saved, result.live, ?_⟩⟩
  intro p outside
  rw [result.memory, branch.2.2]
  exact root.frame p outside

theorem paired_rejected_root {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {x : FieldElement} (decoded : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some x)
    (invalid : rootReference x = none) :
    ∃ s t trace, trace.length ≤ 966 + Crypto.BlsFpFromBytes.StandardARM64.stepBound + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length +
        Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu trace s ∧ LinkedExecution (imageAt base) b.cpu trace t ∧
      RejectedHeader a s ∧ RejectedHeader b t := by
  obtain ⟨_, _, trace, bound, beforeA, beforeB, rootA, rootB⟩ := paired_through_root a b same compressed finite decoded
  obtain ⟨outA, afterA, factsA⟩ := reject_after_root a rootA invalid
  obtain ⟨outB, afterB, factsB⟩ := reject_after_root b rootB invalid
  have traceTail : rootFailureEvents base a.cpu = rootFailureEvents base b.cpu := by
    have sp : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) same.stack
    rw [rootFailureEvents, rootFailureEvents, sp, same.returnAddress]
  refine ⟨outA, outB, _, ?_, beforeA.append afterA, beforeB.append (traceTail.symm ▸ afterB), factsA, factsB⟩
  rw [List.length_append]
  change trace.length + 10 ≤ _
  omega

end Crypto.BlsG1Uncompress.ARM64
