import Proofs.KzgValidateG1.RISCVBlocks
import Proofs.BlsKeyValidate.RISCVSchedule

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

namespace Crypto.KzgValidateG1.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun Path)
open Crypto.ARM64.Imported (canRead_cells_eq canWrite_cells_eq)
open Crypto.BlsKeyValidatePoint.RISCV64 (Projection)

theorem WrapperRun.append {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {a b : List Event}
    (first : WrapperRun env tick m s a n t) (rest : WrapperRun env (tick + a.length) n t b k u) :
    WrapperRun env tick m s (a ++ b) k u := by
  induction first with
  | nil => exact rest
  | cons head later ih =>
    exact .cons head (ih (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using rest))

theorem WrapperRun.frame {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (path : WrapperRun env tick m s es n t) (p : Addr) (hold : P p)
    (none : ∀ e ∈ es, ∀ a ∈ e.accesses, ¬a.writes p) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons op tick m n f s t out e es inst later ih =>
    have here := op.frame (s.write (env.advance tick s)) p
      (fun a mem => none e List.mem_cons_self a (inst.observes ▸ mem))
    rw [inst.effect] at here
    exact (ih (fun e em => none e (List.mem_cons_of_mem _ em))).trans
      (here.trans (env.preserves tick s p hold).symm)

theorem WrapperRun.grants {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (path : WrapperRun env tick m s es n t) (p : Addr) (hold : P p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction path with
  | nil => exact ⟨rfl,id⟩
  | @cons op tick m n f s t out e es inst later ih =>
    let live := s.write (env.advance tick s)
    have cells : Crypto.ARM64.Imported.CellsOnRange live.mem s.mem p 1 := by
      intro j bound
      have zero : j = 0 := by omega
      simpa [zero] using (env.preserves tick s p hold).symm
    have beforeW := canWrite_cells_eq _ _ _ _ cells
    have beforeR := canRead_cells_eq _ _ _ _ cells
    have after : (op.step live).mem.canWrite p 1 = live.mem.canWrite p 1 ∧
        (live.mem.canRead p 1 = true → (op.step live).mem.canRead p 1 = true) := by
      cases op with
      | baseline op => exact Projection.grants .aes op live p
      | loadUnsignedHalf => exact ⟨rfl,id⟩
    rw [inst.effect] at after
    exact ⟨ih.1.trans (after.1.trans beforeW), fun h => ih.2 (after.2 (beforeR.trans h))⟩

structure WrapperPath (scope : BorrowScope) (env : MemorySchedule scope.protected)
    (tick : Nat) (m : Machine) (s : CPU) (es : List Event) (n : Machine) (t : CPU) : Prop where
  run : WrapperRun env tick m s es n t
  state : StateAgrees n t
  system : SystemRegistersAgree m n
  owned : ∀ e ∈ es, e.owned scope

theorem WrapperPath.frame {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (p : Addr) (path : WrapperPath scope env tick m s es n t)
    (hold : scope.protected p) (forbid : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p :=
  path.run.frame p hold (fun e he a ha wrote => forbid ((path.owned e he a ha).2.1 p wrote))

theorem run_plan {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {s curr expected : CPU} {tick : Nat} {m : Machine} {es : List Event}
    (plan : Plan base scope s es expected)
    (code : ScheduledCode env Image.riscvInstructions base curr)
    (same : BorrowAgreement scope.protected s curr) (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard m) (state : StateAgrees m curr) :
    ∃ n out, WrapperPath scope env tick m curr es n out ∧ BorrowAgreement scope.protected expected out := by
  obtain ⟨n,out,run,agree,state',system⟩ := plan.schedule code ram same board state
  exact ⟨n,out,⟨run,state',system,plan.owned⟩,agree⟩

/-- Each child event comes from the already-verified point validator and each wrapper
event comes from an actual Sail retirement, sharing the original caller schedule. -/
inductive Execution {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List Event → Machine → CPU → Prop where
  | wrapper {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
      (run : WrapperRun env tick m s es n t) :
      Execution env tick m s es n t
  | called {tick : Nat} {m n k f : Machine} {s t u out : CPU} {a c : List Event} {b : List (List Access)}
      (first : WrapperRun env tick m s a n t)
      (child : NativeRun env (tick + a.length) n t b k u)
      (last : WrapperRun env (tick + a.length + b.length) k u c f out) :
      Execution env tick m s (a ++ b.map Event.baseline ++ c) f out

theorem Execution.frame {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (walk : Execution env tick m s es n t) (p : Addr) (hold : P p)
    (none : ∀ e ∈ es, ∀ a ∈ e.accesses, ¬a.writes p) :
    t.mem.cells p = s.mem.cells p := by
  cases walk with
  | wrapper run => exact run.frame p hold none
  | called first child last =>
    have fromFirst := first.frame p hold (fun e he => none e (List.mem_append_left _ (List.mem_append_left _ he)))
    have fromChild := child.frame p hold (fun e he a ha =>
      none (.baseline e) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))
        (memoryEvent a) (List.mem_map_of_mem ha))
    have fromLast := last.frame p hold (fun e he => none e (List.mem_append_right _ he))
    exact fromLast.trans (fromChild.trans fromFirst)

end Crypto.KzgValidateG1.RISCV64
