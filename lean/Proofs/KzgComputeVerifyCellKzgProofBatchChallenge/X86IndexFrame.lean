import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexTrace

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry

open Crypto.Baseline (Address Region CallAccess Authority AccessEvent EnvironmentAccess)
open Crypto.Poly1305.X86_64 (Replay ScheduledExecution)
open Crypto.KzgCellIndices.X86_64
open Crypto.Kzg.ComputeChallenge.X86_64 (nested nested_holds)
open Crypto.Reference.KzgCellIndices (check)
open X86
open Crypto.X86_64 (ReportedAccess)

variable {b : Buffers} {q : Request} {stack : Region} {fixed : Region → Prop}
  {base : Address} {s : Cpu}
  (a : IndexEntry b q stack fixed base s)
  (auth : Authority) (rights : Access s b stack fixed base auth)
  (env : Crypto.X86_64.Environment (ownership b stack fixed)) (tick : Nat)

open Crypto.Kzg.ComputeCells.X86_64 (Holds Unwritten)

open Crypto.Poly1305.X86_64 (local_memory_effect localAccesses_overlay)
open Crypto.X86_64 (Environment Event)

private theorem frame {child : Crypto.Baseline.BorrowScope}
    {schedule : Environment child} {k : Nat} {p : Address} {es : List Event} {out : Cpu}
    (path : ScheduledExecution instructions base auth schedule k s es out)
    (h : Holds schedule p) (off : Unwritten p es) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step i v _ op _ data live _ form observed _ _ ih =>
    let actual : Cpu := {v with mem := schedule.memory i v}
    have obs := (localAccesses_overlay v actual.mem op).trans observed
    obtain ⟨effect,writes,applied,_⟩ :=
      local_memory_effect op actual actual.mem data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => off _ List.mem_cons_self (writes p hit)
    have same : (step op actual).mem.read p = v.mem.read p := by
      rw [applied,effect.frame _ _ away]
      exact h i v
    exact (ih (fun e hit => off e (List.mem_cons_of_mem _ hit))).trans same

theorem preserves {es : List Event} {out : Cpu}
    (path : ScheduledExecution instructions base auth (nested env tick a.grants) 0 s es out)
    (safe : ∀ e ∈ es, CallAccess (scope base s) (ReportedAccess e.1 e.2.1 e.2.2)) :
    ∀ p, (ownership b stack fixed).protected p → out.mem.read p = s.mem.read p := by
  intro p hit
  apply frame auth path (nested_holds env tick a.grants hit)
  exact fun e he w => (safe e he).2.1 p w

#print axioms preserves
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.IndexEntry
