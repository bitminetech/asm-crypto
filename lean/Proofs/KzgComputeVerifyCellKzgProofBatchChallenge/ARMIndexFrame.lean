import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexTrace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.ARM64
open Crypto.Kzg.ComputeChallenge.ARM64 (nested nested_holds)
open Crypto.Reference.KzgCellIndices (check)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : Arm64.State}
  (a : IndexEntry b q stack fixed base s)
  (env : BorrowEnvironment (ownership b stack fixed) (fun _ => True)) (tick : Nat)

open Crypto.Kzg.ComputeCells.ARM64 (Holds Unwritten)

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Kzg.Domain.Qualified.ARM64 (operation_frame)

private theorem frame {scope : Crypto.Baseline.BorrowScope}
    {schedule : BorrowEnvironment scope (fun _ => True)} {k : Nat} {p : Address}
    {out : Arm64.State} {es : List InstructionObservation}
    (path : ScheduledExecution (image base) schedule k s es out)
    (h : Holds schedule p) (off : Unwritten p es) : out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step i v _ op _ allowed _ _ _ _ _ ih =>
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans
      ((operation_frame (.localStep allowed) (schedule.advance i v) p
        (off _ List.mem_cons_self)).trans (h i v))

theorem preserves {es : List Crypto.ARM64.Imported.InstructionObservation} {out : Arm64.State}
    (path : ScheduledExecution (image base) (nested env tick a.grants) 0 s es out)
    (safe : ∀ e ∈ es, CallAccess (scope base s) (observedAccessEvent e)) :
    ∀ p, (ownership b stack fixed).protected p → out.mem.cells p = s.mem.cells p := by
  intro p hit
  apply frame path (nested_holds env tick a.grants hit)
  exact fun e he w => (safe e he).2.1 p w

#print axioms preserves
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.IndexEntry
