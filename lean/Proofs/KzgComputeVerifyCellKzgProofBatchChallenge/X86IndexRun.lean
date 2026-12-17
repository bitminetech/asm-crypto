import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexEntry
import Proofs.KzgComputeChallenge.X86Nested

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.ComputeChallenge.X86_64 (nested restrict_event)
open Crypto.Reference.KzgCellIndices (check)
open X86
open Crypto.X86_64 (ReportedAccess)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : Cpu}
  (a : IndexEntry b q stack fixed base s) (space : Allocation b q stack fixed)
  (auth : Authority) (rights : Access s b stack fixed base auth)
  (env : Crypto.X86_64.Environment (ownership b stack fixed)) (tick : Nat)

theorem run_indices :
    ∃ serial out events, Replay instructions base auth s (pointerCode (publicInput s)) events serial ∧
      ScheduledExecution instructions base auth (nested env tick a.grants) 0 s events out ∧
      events.length ≤ 5 * q.n + 5 ∧ Result (a.call space auth rights) out ∧
      out.regs.get .rax = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number ∧
      (∀ e ∈ events, CallAccess (scope base s) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      ∀ e ∈ events, CallAccess (ownership b stack fixed) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨serial,out,events,replay,path,bound,result,allowed⟩ :=
    run_call (a.call space auth rights) (nested env tick a.grants)
  refine ⟨serial,out,events,replay,path,?_,result,a.status space auth rights result,allowed,?_⟩
  · rw [← a.count_eq]
    exact bound
  · exact fun e he => a.grants.widen (allowed e he)

#print axioms run_indices
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry
