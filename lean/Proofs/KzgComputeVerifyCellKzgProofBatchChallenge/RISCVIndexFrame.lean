import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexTrace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.RISCV64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.RISCV64
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested nested_holds)
open Crypto.Reference.KzgCellIndices (check)
open Crypto.RISCV64 (CPU MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : CPU}
  (a : IndexEntry b q stack fixed base s)
  (env : MemorySchedule (ownership b stack fixed).protected) (tick : Nat)

open Crypto.Kzg.ComputeCells.RISCV64 (Holds Unwritten)

open Crypto.Kzg.ComputeCells.RISCV64 (sail_keeps)

theorem preserves {es : List (List Crypto.RISCV64.Access)} {out : CPU} {m n : Machine}
    (path : OpSchedule polyInstruction Op.width Op.step Op.accesses (nested env tick a.grants) 0 m s es n out)
    (safe : ∀ e ∈ es, ∀ x ∈ e, CallAccess (scope base s) (memoryEvent x)) :
    ∀ p, (ownership b stack fixed).protected p → out.mem.cells p = s.mem.cells p := by
  intro p hit
  apply sail_keeps path (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
    (nested_holds env tick a.grants hit)
  exact fun e he x hx w => (safe e he x hx).2.1 p w

#print axioms preserves
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.IndexEntry
