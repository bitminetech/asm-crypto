import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexEntry
import Proofs.KzgComputeChallenge.RISCVNested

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
  (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
  (env : MemorySchedule (ownership b stack fixed).protected) (tick : Nat)

def child (event : Nat → CPU → AccessEvent)
    (permitted : ∀ i t, EnvironmentAccess (ownership b stack fixed) (event i t)) :
    (a.call space).Environment where
  schedule := nested env tick a.grants
  event i := event (tick + i)
  permitted i t := restrict_event a.grants (permitted (tick + i) t)


theorem run_indices (event : Nat → CPU → AccessEvent)
    (permitted : ∀ i t, EnvironmentAccess (ownership b stack fixed) (event i t)) :
    ∃ serial out events, Replay instructions base s (invocationOps s) events serial ∧
      ScheduledExecution instructions base (nested env tick a.grants) 0 s (invocationOps s) events out ∧
      events.length ≤ 5 * q.n + 5 ∧ Result (a.call space) out ∧
      out.reg 10 = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scope base s) (memoryEvent x)) ∧
      ∀ e ∈ events, ∀ x ∈ e, CallAccess (ownership b stack fixed) (memoryEvent x) := by
  obtain ⟨serial,out,events,replay,path,bound,result,allowed⟩ :=
    run_call (a.call space) (a.child space env tick event permitted)
  refine ⟨serial,out,events,replay,path,?_,result,a.status space result,allowed,?_⟩
  · rw [← a.count_eq]
    exact bound
  · exact fun e he x hx => a.grants.widen (allowed e he x hx)

#print axioms run_indices

theorem run_sail (placed : SailEnvironment (a.call space))
    (schedule : placed.legacy.schedule = nested env tick a.grants) :
    ∃ serial out events actual, Replay instructions base s (invocationOps s) events serial ∧
      OpSchedule polyInstruction Op.width Op.step Op.accesses (nested env tick a.grants)
        0 placed.machine s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree placed.machine actual ∧
      events.length ≤ 5 * q.n + 5 ∧ Result (a.call space) out ∧
      out.reg 10 = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scope base s) (memoryEvent x)) ∧
      ∀ e ∈ events, ∀ x ∈ e, CallAccess (ownership b stack fixed) (memoryEvent x) := by
  obtain ⟨serial,out,events,replay,path,bound,result,allowed⟩ :=
    run_call (a.call space) placed.legacy
  obtain ⟨actual,sail,final,system⟩ := sailTransfer.realize
    (base := base) (call := a.call space) placed (events := events) (out := out) path
  refine ⟨serial,out,events,actual,replay,?_,final,system,?_,result,a.status space result,allowed,?_⟩
  · rw [← schedule]
    exact sail
  · rw [← a.count_eq]
    exact bound
  · exact fun e he x hx => a.grants.widen (allowed e he x hx)

#print axioms run_sail
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.IndexEntry
