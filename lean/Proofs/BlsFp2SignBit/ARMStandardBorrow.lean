import Proofs.BlsFp2SignBit.ARMStandardEntry
import Proofs.ARM64.LinkedExecution

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule Operation)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

def stationary (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem stationary_serial {Kind : Type} {images : Kind → Arm64.Program}
    {scope : BorrowScope} {tick : Nat} {s t : State} {seen : List InstructionObservation}
    (run : LinkedSchedule images (stationary scope) tick s seen t)
    (running : t.status = .Running) : LinkedExecution images s seen t := by
  induction run with
  | nil => exact .nil _ running
  | step allowed live site fetch _ _ _ ih => exact .step allowed live site fetch (ih running)

theorem rebase {Kind : Type} {images : Kind → Arm64.Program} {scope : BorrowScope}
    {s t actual : State} {seen : List InstructionObservation}
    (run : LinkedExecution images s seen t) (rights : ScopedPermissions scope s.mem)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem)
    (live : t.status = .Running) :
    ∃ after, LinkedExecution images actual seen after ∧
      CPUProjection t = CPUProjection after ∧ SameCellsOn scope.protected t.mem after.mem := by
  obtain ⟨after, replay, paired, same⟩ := run.scheduled (stationary scope) rights 0 actual cpu cells
  exact ⟨after, stationary_serial replay ((congrArg State.status paired).symm.trans live), paired, same⟩

noncomputable def childMemory (scope : BorrowScope) (m : Arm64.Memory) : Arm64.Memory := by
  classical
  exact ⟨fun p => if scope.protected p then m.cells p else none⟩

noncomputable def childView (scope : BorrowScope) (s : State) : State := s.setMem (childMemory scope s.mem)

theorem child_agrees (scope : BorrowScope) (s : State) :
    SameCellsOn scope.protected (childView scope s).mem s.mem := by
  intro p inside
  simp [childView, childMemory, State.setMem, inside]

theorem child_cpu (scope : BorrowScope) (s : State) : CPUProjection (childView scope s) = CPUProjection s := by
  cases s
  rfl

theorem child_permissions (scope : BorrowScope) (s : State)
    (writes : ∀ p, scope.protected p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true → scope.exclusive p) :
    ScopedPermissions scope (childView scope s).mem := by
  have same (p : Word) (inside : scope.protected p) : (childView scope s).mem.perm p = s.mem.perm p := by
    unfold Arm64.Memory.perm
    rw [child_agrees scope s p inside]
  have empty (p : Word) (outside : ¬scope.protected p) : (childView scope s).mem.perm p = none := by
    simp [childView, childMemory, Arm64.Memory.perm, State.setMem, outside]
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    by_contra outside
    simp [empty p outside] at read
  · intro p execute
    by_contra outside
    simp [empty p outside] at execute
  · intro p write
    by_cases inside : scope.protected p
    · rw [same p inside] at write
      exact writes p inside write
    · simp [empty p inside] at write

end Crypto.BlsFp2SignBit.ARM64.StandardCall
