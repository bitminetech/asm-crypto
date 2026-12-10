import Proofs.BlsG1Uncompress.ARMThroughRoot
import Proofs.BlsG1Uncompress.ARMExit
import Proofs.BlsG1Uncompress.ARMRejectHeader
import Proofs.BlsG1Uncompress.ARMStatusBranch

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (frameMem)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2600000 in
theorem reject_root {base : Address} (c : Invocation base) {x : FieldElement}
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (finite : (wireHeader c.cpu).getLsbD 6 = false)
    (decoded : BlsFpFromBytes.reference (clearedEncoding c.cpu) = some x)
    (invalid : rootReference x = none) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ RejectedHeader c out := by
  obtain ⟨pre, _, rootRun, root⟩ := through_root c compressed finite decoded
  have status : pre.readReg64 .x0 = 10#64 := by
    rw [root.status, invalid]
    rfl
  let exit := execute StatusSite.sqrt.branch pre
  have branch := test_status .sqrt root.cursor root.context
  have noRoot : Cursor base c.cpu exit ExitLane.failure.offset := by
    have target := branch.2.1
    rw [status] at target
    exact target
  have mem := branch.2.2
  have context := root.context.advance branch.1
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
  obtain ⟨_, leave, returned⟩ := exit_call c .failure noRoot context
    (fun p held => (congrArg (fun m : Arm64.Memory => m.cells p) mem).trans (root.saved p held))
  refine ⟨_, _, (rootRun.append branch.1).append leave,
    ⟨returned.value, returned.pc, returned.stack, returned.saved, returned.live, ?_⟩⟩
  intro p outside
  rw [returned.memory, mem]
  exact root.frame p outside

end Crypto.BlsG1Uncompress.ARM64
