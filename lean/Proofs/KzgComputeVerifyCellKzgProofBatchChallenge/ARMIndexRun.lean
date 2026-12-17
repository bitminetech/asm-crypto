import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexEntry
import Proofs.KzgComputeChallenge.ARMNested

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
  (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
  (env : BorrowEnvironment (ownership b stack fixed) (fun _ => True)) (tick : Nat)

theorem run_indices :
    ∃ serial out events, Replay (image base) s (pointerCode (publicInput s)) events serial ∧
      ScheduledExecution (image base) (nested env tick a.grants) 0 s events out ∧
      events.length ≤ 5 * q.n + 4 ∧ Result (a.call space) out ∧
      out.readReg64 .x0 = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number ∧
      (∀ e ∈ events, CallAccess (scope base s) (observedAccessEvent e)) ∧
      ∀ e ∈ events, CallAccess (ownership b stack fixed) (observedAccessEvent e) := by
  obtain ⟨serial,out,events,replay,path,bound,result,allowed⟩ :=
    run_call (a.call space) (nested env tick a.grants)
  refine ⟨serial,out,events,replay,path,?_,result,a.status space result,allowed,?_⟩
  · rw [← a.count_eq]
    exact bound
  · exact fun e he => a.grants.widen (allowed e he)

#print axioms run_indices
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry
