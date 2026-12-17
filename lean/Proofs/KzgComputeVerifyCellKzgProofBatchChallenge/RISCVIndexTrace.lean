import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexRun

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.RISCV64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.RISCV64
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested restrict_event)
open Crypto.Reference.KzgCellIndices (check)
open Crypto.RISCV64 (CPU MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : CPU}
  (a : IndexEntry b q stack fixed base s)
  (env : MemorySchedule (ownership b stack fixed).protected) (tick : Nat)

include a in
theorem trace {serial : CPU} {events : List (List Crypto.RISCV64.Access)}
    (path : Replay instructions base s (invocationOps s) events serial) :
    events = [.fetch base 2, .read b.indexCount.base .double] ::
      invocationTrace (base + 2) b.cellIndices.data (indexBytes q.cellIndices) := by
  rw [path.observations_eq]
  unfold invocationOps publicInput inputCount
  rw [pointer_observations,show Crypto.KzgCellIndices.inputs s.mem.read64 (s.reg 10) (loadedCount s).toNat =
    indexBytes q.cellIndices from a.decode,a.pc,a.input,a.countAddress]

#print axioms trace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.IndexEntry
