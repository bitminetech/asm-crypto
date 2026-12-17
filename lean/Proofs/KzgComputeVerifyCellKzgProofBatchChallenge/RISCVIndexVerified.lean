import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexFrame
import Proofs.KzgComputeChallenge.RISCVNested

set_option autoImplicit false
set_option maxHeartbeats 2800000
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


variable {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop} {base : Address}
    {s : CPU}

def publicTrace (b : Buffers) (q : Request) (base : Address) : Trace :=
  [.fetch base 2, .read b.indexCount.base .double] ::
      invocationTrace (base + 2) b.cellIndices.data (indexBytes q.cellIndices)

structure Resources (b : Buffers) (stk : Region) (fixed : Region → Prop) {base : Address} (s : CPU) where
  env : MemorySchedule (ownership b stk fixed).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ i v, EnvironmentAccess (ownership b stk fixed) (event i v)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine s
  placement : ChunkCodePlacement instructions base s.mem
  suffix : ∀ i : Fin fetchSuffix.size,
    s.mem.read8 (base + BitVec.ofNat 64 (Crypto.Keccak256.byteLength instructions + i.val)) =
      fetchSuffix[i].toBitVec
  ram : ∀ p, (ownership b stk fixed).protected p → RAMWindow p 1

variable (h : IndexEntry b q stk fixed base s) (space : Allocation b q stk fixed)
  (ctx : Resources b stk fixed (base := base) s) (tick : Nat)

def placed : SailEnvironment (h.call space) where
  legacy := h.child space ctx.env tick ctx.event ctx.permitted
  machine := ctx.machine
  board := ctx.board
  initial := ctx.initial
  placement := ctx.placement
  suffix := ctx.suffix
  ram p hit := ctx.ram p (h.grants.protects p hit)

structure Checked (es : Trace) (out : CPU) : Prop where
  path : ∃ last, OpSchedule polyInstruction Op.width Op.step Op.accesses (nested ctx.env tick h.grants)
    0 ctx.machine s es last out ∧ StateAgrees last out ∧ SystemRegistersAgree ctx.machine last
  bound : es.length ≤ 5 * q.n + 5
  result : Result (h.call space) out
  status : out.reg 10#5 = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number
  allowed : Allowed (ownership b stk fixed) es
  keeps : ∀ p, (ownership b stk fixed).protected p → out.mem.cells p = s.mem.cells p

theorem execute_checked :
    ∃ out, Checked h space ctx tick (publicTrace b q base) out := by
  obtain ⟨serial,out,es,last,replay,path,final,system,bound,result,status,safe,outer⟩ :=
    h.run_sail space ctx.env tick (placed h space ctx tick) rfl
  have obs := h.trace replay
  change es = publicTrace b q base at obs
  rw [← obs]
  refine ⟨out,⟨last,path,final,system⟩,bound,result,status,outer,?_⟩
  exact h.preserves ctx.env tick path safe

#print axioms execute_checked
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.IndexEntry
