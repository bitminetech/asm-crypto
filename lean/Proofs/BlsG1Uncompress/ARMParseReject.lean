import Proofs.BlsG1Uncompress.ARMThroughParse
import Proofs.BlsG1Uncompress.ARMStatusBranch
import Proofs.BlsG1Uncompress.ARMExit
import Proofs.BlsG1Uncompress.ARMRejectHeader

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

def parseFailureEvents (base : Address) (origin : State) : List InstructionObservation :=
  statusObservation .parse base (workingStack origin) 10#64 ::
    returnEvents (base + BitVec.ofNat 64 ExitLane.failure.offset) (workingStack origin) (origin.readReg64 .lr)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
private theorem reject_after_parse {base : Address} (c : Invocation base) {pre : State}
    (parsed : ThroughParse base c.cpu pre)
    (invalid : Crypto.BlsFpFromBytes.reference (clearedEncoding c.cpu) = none) :
    ∃ out, LinkedExecution (imageAt base) pre (parseFailureEvents base c.cpu) out ∧ RejectedHeader c out := by
  have status : pre.readReg64 .x0 = 10#64 := by
    rw [parsed.status, Crypto.BlsFpFromBytes.status, invalid]
    rfl
  let exit := execute StatusSite.parse.branch pre
  have branch := test_status .parse parsed.cursor parsed.context
  have failure : Cursor base c.cpu exit ExitLane.failure.offset := by
    have correct := branch.2.1
    rw [status] at correct
    exact correct
  have context := parsed.context.advance branch.1
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2)
  have kept (p) (held : (saveArea c.cpu).Contains p) :
      exit.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) branch.2.2).trans (parsed.saved p held)
  obtain ⟨finishRun, result⟩ := exit_call_traced c .failure failure context kept
  have tested := branch.1
  rw [status_observation .parse parsed.cursor parsed.context, status] at tested
  rw [failure.pc, failure.stack] at finishRun
  refine ⟨_, tested.append finishRun, ⟨result.value, result.pc, result.stack, result.saved, result.live, ?_⟩⟩
  intro p outside
  rw [result.memory, branch.2.2]
  exact parsed.frame p outside

theorem reject_parse {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (invalid : Crypto.BlsFpFromBytes.reference (clearedEncoding c.cpu) = none) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ RejectedHeader c out := by
  obtain ⟨_, _, path, parsed⟩ := through_parse c compressed finite
  obtain ⟨out, rejected, facts⟩ := reject_after_parse c parsed invalid
  exact ⟨out, _, path.append rejected, facts⟩

theorem paired_rejected_parse {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    (invalid : Crypto.BlsFpFromBytes.reference (clearedEncoding a.cpu) = none) :
    ∃ s t trace, trace.length ≤ 37 + Crypto.BlsFpFromBytes.StandardARM64.stepBound ∧
      LinkedExecution (imageAt base) a.cpu trace s ∧ LinkedExecution (imageAt base) b.cpu trace t ∧
      RejectedHeader a s ∧ RejectedHeader b t := by
  obtain ⟨_, _, trace, bound, beforeA, beforeB, parsedA, parsedB⟩ := paired_through_parse a b same compressed finite
  have other : Crypto.BlsFpFromBytes.reference (clearedEncoding b.cpu) = none := by
    simpa only [clearedEncoding, same.encoding] using invalid
  obtain ⟨outA, afterA, factsA⟩ := reject_after_parse a parsedA invalid
  obtain ⟨outB, afterB, factsB⟩ := reject_after_parse b parsedB other
  have traceTail : parseFailureEvents base a.cpu = parseFailureEvents base b.cpu := by
    have sp : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) same.stack
    rw [parseFailureEvents, parseFailureEvents, sp, same.returnAddress]
  refine ⟨outA, outB, _, ?_, beforeA.append afterA, beforeB.append (traceTail.symm ▸ afterB), factsA, factsB⟩
  rw [List.length_append]
  change trace.length + 10 ≤ 37 + Crypto.BlsFpFromBytes.StandardARM64.stepBound
  omega

end Crypto.BlsG1Uncompress.ARM64
