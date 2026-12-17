import Proofs.KzgComputeBlobKzgProof.RISCVAdmission

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Crypto.BlsKeyValidatePoint.RISCV64
open Crypto.RISCV64 (CPU Addr Access Width Instruction MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine OpSchedule)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)

/-- The outer schedule preserves other caller bytes even when the child does not borrow them. -/
private theorem caller_segment_frame {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {m n : Machine} {s t : CPU}
    {events : List (List Access)} (checked : Projection α project width apply observe)
    (run : OpSchedule project width apply observe env tick m s events n t) (p : Addr) (hold : Holds env p)
    (outside : ∀ e ∈ events, NoWrite e p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    have later := ih (fun e h => outside e (List.mem_cons_of_mem _ h))
    have curr := checked.frame op (s.write (env.advance tick s)) p (outside _ List.mem_cons_self)
    exact later.trans (curr.trans (hold tick s))

theorem NativeRun.caller_frame {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : NativeRun env tick m s events n t) (p : Addr) (hold : Holds env p)
    (outside : ∀ e ∈ events, NoWrite e p) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | segment checked path rest ih =>
    exact (ih (fun e h => outside e (List.mem_append_right _ h))).trans
      (caller_segment_frame checked path p hold (fun e h => outside e (List.mem_append_left _ h)))

private theorem caller_segment_grants {α : Type} {project : _ → Option α} {width : α → Nat}
    {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {m n : Machine} {s t : CPU}
    {events : List (List Access)} (checked : Projection α project width apply observe)
    (run : OpSchedule project width apply observe env tick m s events n t) (p : Addr) (hold : Holds env p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction run with
  | nil => exact ⟨rfl, id⟩
  | @cons tick m next final s out op ast events decoded projection step tail ih =>
    have window : Crypto.ARM64.Imported.CellsOnRange (env.advance tick s) s.mem p 1 := by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using (hold tick s)
    have write := Crypto.ARM64.Imported.canWrite_cells_eq _ _ _ _ window
    have read := Crypto.ARM64.Imported.canRead_cells_eq _ _ _ _ window
    have opProof := checked.grants op (s.write (env.advance tick s)) p
    exact ⟨ih.1.trans (opProof.1.trans write), fun before => ih.2 (opProof.2 (read.trans before))⟩

theorem NativeRun.caller_grants {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)} (run : NativeRun env tick m s events n t)
    (p : Addr) (hold : Holds env p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction run with
  | nil => exact ⟨rfl, id⟩
  | segment checked path rest ih =>
    have here := caller_segment_grants checked path p hold
    exact ⟨ih.1.trans here.1, fun h => ih.2 (here.2 h)⟩

end Crypto.BlsKeyValidatePoint.RISCV64

namespace Crypto.KzgValidateG1.RISCV64
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun Path)
open Crypto.ARM64.Imported (canRead_cells_eq canWrite_cells_eq)
open Crypto.BlsKeyValidatePoint.RISCV64 (Projection)

theorem WrapperRun.caller_frame {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (path : WrapperRun env tick m s es n t) (p : Addr) (hold : Holds env p)
    (none : ∀ e ∈ es, ∀ a ∈ e.accesses, ¬a.writes p) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons op tick m n f s t out e es inst later ih =>
    have here := op.frame (s.write (env.advance tick s)) p
      (fun a mem => none e List.mem_cons_self a (inst.observes ▸ mem))
    rw [inst.effect] at here
    exact (ih (fun e em => none e (List.mem_cons_of_mem _ em))).trans
      (here.trans (hold tick s))

theorem WrapperRun.caller_grants {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (path : WrapperRun env tick m s es n t) (p : Addr) (hold : Holds env p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  induction path with
  | nil => exact ⟨rfl,id⟩
  | @cons op tick m n f s t out e es inst later ih =>
    let live := s.write (env.advance tick s)
    have cells : Crypto.ARM64.Imported.CellsOnRange live.mem s.mem p 1 := by
      intro j bound
      have zero : j = 0 := by omega
      simpa [zero] using (hold tick s)
    have beforeW := canWrite_cells_eq _ _ _ _ cells
    have beforeR := canRead_cells_eq _ _ _ _ cells
    have after : (op.step live).mem.canWrite p 1 = live.mem.canWrite p 1 ∧
        (live.mem.canRead p 1 = true → (op.step live).mem.canRead p 1 = true) := by
      cases op with
      | baseline op => exact Projection.grants .aes op live p
      | loadUnsignedHalf => exact ⟨rfl,id⟩
    rw [inst.effect] at after
    exact ⟨ih.1.trans (after.1.trans beforeW), fun h => ih.2 (after.2 (beforeR.trans h))⟩

theorem Execution.caller_frame {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (walk : Execution env tick m s es n t) (p : Addr) (hold : Holds env p)
    (none : ∀ e ∈ es, ∀ a ∈ e.accesses, ¬a.writes p) :
    t.mem.cells p = s.mem.cells p := by
  cases walk with
  | wrapper run => exact run.caller_frame p hold none
  | called first child last =>
    have fromFirst := first.caller_frame p hold (fun e he => none e (List.mem_append_left _ (List.mem_append_left _ he)))
    have fromChild := child.caller_frame p hold (fun e he a ha =>
      none (.baseline e) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he)))
        (memoryEvent a) (List.mem_map_of_mem ha))
    have fromLast := last.caller_frame p hold (fun e he => none e (List.mem_append_right _ he))
    exact fromLast.trans (fromChild.trans fromFirst)

theorem Execution.caller_grants {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m n : Machine} {s t : CPU} {es : List Event}
    (walk : Execution env tick m s es n t) (p : Addr) (hold : Holds env p) :
    t.mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → t.mem.canRead p 1 = true) := by
  cases walk with
  | wrapper run => exact run.caller_grants p hold
  | called first child last =>
    have a := first.caller_grants p hold
    have b := child.caller_grants p hold
    have c := last.caller_grants p hold
    exact ⟨c.1.trans (b.1.trans a.1), fun h => c.2 (b.2 (a.2 h))⟩

#print axioms Execution.caller_grants
#print axioms Execution.caller_frame
end Crypto.KzgValidateG1.RISCV64
