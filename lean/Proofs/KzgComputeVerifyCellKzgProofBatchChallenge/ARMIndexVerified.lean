import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexFrame
import Proofs.KzgComputeChallenge.ARMNested

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.ARM64
open Crypto.Kzg.ComputeChallenge.ARM64 (nested restrict_event)
open Crypto.Reference.KzgCellIndices (check)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)

open Arm64 (State)

variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop} {base : Address}
    {s : State}

def publicTrace (b : Buffers) (q : Request) (base : Address) (s : State) : Trace :=
  observation base (base + 4) s.sp [⟨false,b.indexCount.base,8⟩] ::
      invocationTrace (base + 4) s.sp b.cellIndices.data (s.readReg64 .lr)
        (indexBytes q.cellIndices)

structure Resources (b : Buffers) (stk : Region) (fixed : Region → Prop) where
  env : BorrowEnvironment (ownership b stk fixed) (fun _ => True)

variable (h : IndexEntry b q stk fixed base s) (space : Allocation b q stk fixed)
  (ctx : Resources b stk fixed) (tick : Nat)

structure Checked (es : Trace) (out : State) : Prop where
  path : ScheduledExecution (image base) (nested ctx.env tick h.grants) 0 s es out
  bound : es.length ≤ 5 * q.n + 4
  result : Result (h.call space) out
  status : out.readReg64 .x0 = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number
  allowed : Allowed (ownership b stk fixed) es
  keeps : ∀ p, (ownership b stk fixed).protected p → out.mem.cells p = s.mem.cells p

theorem execute_checked :
    ∃ out, Checked h space ctx tick (publicTrace b q base s) out := by
  obtain ⟨serial,out,es,replay,path,bound,result,status,safe,outer⟩ :=
    h.run_indices space ctx.env tick
  have obs := h.trace space replay
  change es = publicTrace b q base s at obs
  rw [← obs]
  refine ⟨out,path,bound,result,status,outer,?_⟩
  exact h.preserves ctx.env tick path safe

#print axioms execute_checked
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry
