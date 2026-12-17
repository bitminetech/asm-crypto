import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexRun

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.ARM64
open Crypto.Kzg.ComputeChallenge.ARM64 (nested restrict_event)
open Crypto.Reference.KzgCellIndices (check)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : Arm64.State}
  (a : IndexEntry b q stack fixed base s)
  (env : BorrowEnvironment (ownership b stack fixed) (fun _ => True)) (tick : Nat)

open Crypto.ARM64.Imported (caller_region_read InstructionObservation)
open Crypto.KzgCellIndices (allowed_index_read)

include a in
theorem trace (space : Allocation b q stack fixed) {serial : Arm64.State}
    {events : List InstructionObservation}
    (path : Replay (image base) s (pointerCode (publicInput s)) events serial) :
    events = observation base (base + 4) s.sp [⟨false,b.indexCount.base,8⟩] ::
      invocationTrace (base + 4) s.sp b.cellIndices.data (s.readReg64 .lr)
        (indexBytes q.cellIndices) := by
  let call := a.call space
  have count : s.mem.canRead (s.readReg64 .x1) 8 = true := by
    have h := caller_region_read s.mem (countRegion s) call.countValid
      call.countReadable 0 8 (by change 8 ≤ 8; decide)
    simpa [countRegion] using h
  have reads := fun j (lt : j < inputCount s) =>
    allowed_index_read s.mem _ _ j call.extent lt call.inputReadable
  rw [replay_observations path]
  unfold publicInput inputCount
  rw [pointer_observes s count reads]
  rw [show Crypto.KzgCellIndices.inputs s.mem.read64 (s.readReg64 .x0) (loadedCount s).toNat =
    indexBytes q.cellIndices from a.decode,a.pc,a.countAddress,a.input]

#print axioms trace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry
