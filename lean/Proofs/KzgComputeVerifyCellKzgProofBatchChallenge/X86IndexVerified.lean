import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexFrame
import Proofs.KzgComputeChallenge.X86Nested

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.ComputeChallenge.X86_64 (nested restrict_event)
open Crypto.Reference.KzgCellIndices (check)
open X86
open Crypto.X86_64 (ReportedAccess)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.X86_64 (byteView)

variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop} {base : Address}
    {s : Cpu}

def publicTrace (b : Buffers) (q : Request) (base : Address) (s : Cpu) : Trace :=
  (base,loadCount,[⟨false,s.regs.get .rsi,8⟩]) ::
      invocationTrace (base + 3) b.cellIndices.data (s.regs.get .rsp) (indexBytes q.cellIndices)

structure Resources (b : Buffers) (stk : Region) (fixed : Region → Prop) {base : Address} (s : Cpu) where
  env : Crypto.X86_64.Environment (ownership b stk fixed)
  auth : Authority
  execute : ∀ j < Crypto.Keccak256.byteLength instructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ auth.executable (base + BitVec.ofNat 64 j)
  rights : AccessRights b stk fixed auth

variable (h : IndexEntry b q stk fixed base s) (space : Allocation b q stk fixed)
  (ctx : Resources b stk fixed (base := base) s) (tick : Nat)

def permissions : Access s b stk fixed base ctx.auth where
  executable := ctx.execute
  count := by
    rintro p ⟨j,lt,rfl⟩
    exact ctx.rights.read _ (.inr (.inl (h.countStack _
      (caller_region_contains_offset _ h.countValid _ lt))))
  ret := by
    rintro p ⟨j,lt,rfl⟩
    exact ctx.rights.read _ (.inr (.inl (h.returnStack _
      (caller_region_contains_offset _ h.retValid _ lt))))
  read := ctx.rights.read

structure Checked (es : Trace) (out : Cpu) : Prop where
  path : ScheduledExecution instructions base ctx.auth (nested ctx.env tick h.grants) 0 s es out
  bound : es.length ≤ 5 * q.n + 5
  result : Result (h.call space ctx.auth (permissions h ctx)) out
  status : out.regs.get .rax = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number
  allowed : Allowed (ownership b stk fixed) es
  keeps : ∀ p, (ownership b stk fixed).protected p → (byteView out.mem).cells p = (byteView s.mem).cells p

theorem execute_checked :
    ∃ out, Checked h space ctx tick (publicTrace b q base s) out := by
  obtain ⟨serial,out,es,replay,path,bound,result,status,safe,outer⟩ :=
    h.run_indices space ctx.auth (permissions h ctx) ctx.env tick
  have obs := h.trace ctx.auth (permissions h ctx) replay
  change es = publicTrace b q base s at obs
  rw [← obs]
  refine ⟨out,path,bound,result,status,outer,?_⟩
  exact fun p hit => same_cell_of_read (h.preserves ctx.auth ctx.env tick path safe p hit)

#print axioms execute_checked
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry
