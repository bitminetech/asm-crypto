
import Proofs.HMACSHA256.ARM64Scheduling

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.Borrowing

open Arm64 (Memory State)

abbrev Word := BitVec 64
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (allPerm_true_iff SameCellsOn CPUProjection)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Classical

private noncomputable def borrowedPerm (scope : BorrowScope) (p : Word)
    (perm : Option Arm64.Perm) : Option Arm64.Perm :=
  if scope.protected p then
    perm.map fun flags => { flags with w := flags.w && (flags.x || decide (scope.exclusive p)) }
  else none

/-- Expose the child's byte values everywhere, and only the grants of its borrow. -/
noncomputable def borrowedMemory (scope : BorrowScope) (m : Memory) : Memory :=
  ⟨fun p => (m.cells p).map fun (perm, byte) => (borrowedPerm scope p perm, byte)⟩

noncomputable def borrowedState (scope : BorrowScope) (s : State) : State :=
  s.setMem (borrowedMemory scope s.mem)

@[simp] theorem borrowed_read8 (scope : BorrowScope) (m : Memory) (p : Word) :
    (borrowedMemory scope m).read8 p = m.read8 p := by
  unfold borrowedMemory Arm64.Memory.read8
  cases h : m.cells p <;> simp [h]

@[simp] theorem borrowed_read32 (scope : BorrowScope) (m : Memory) (p : Word) :
    (borrowedMemory scope m).read32 p = m.read32 p := by
  simp only [Arm64.Memory.read32, borrowed_read8]

@[simp] theorem borrowed_read64 (scope : BorrowScope) (m : Memory) (p : Word) :
    (borrowedMemory scope m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, borrowed_read8]

private theorem read_flag (scope : BorrowScope) (m : Memory) (p : Word) :
    ((borrowedMemory scope m).perm p).r = ((m.perm p).r && decide (scope.protected p)) := by
  by_cases held : scope.protected p
  all_goals
    cases h : m.cells p with
    | none => simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]
    | some pair =>
      rcases pair with ⟨perm, byte⟩
      cases perm <;> simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem execute_flag (scope : BorrowScope) (m : Memory) (p : Word) :
    ((borrowedMemory scope m).perm p).x = ((m.perm p).x && decide (scope.protected p)) := by
  by_cases held : scope.protected p
  all_goals
    cases h : m.cells p with
    | none => simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]
    | some pair =>
      rcases pair with ⟨perm, byte⟩
      cases perm <;> simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]

private theorem write_flag (scope : BorrowScope) (m : Memory) (p : Word) :
    (((borrowedMemory scope m).perm p).w && !((borrowedMemory scope m).perm p).x) =
      (((m.perm p).w && !(m.perm p).x) && decide (scope.exclusive p)) := by
  by_cases held : scope.protected p
  · cases h : m.cells p with
    | none => simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, byte⟩
      cases perm with
      | none => simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]
      | some flags =>
        cases test : flags.x <;>
          simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, test, Bool.and_assoc, Arm64.Perm.rwx]
  · have outside : ¬scope.exclusive p := fun hit => held (.inr hit)
    cases h : m.cells p with
    | none => simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, byte⟩
      cases perm <;> simp [borrowedMemory, borrowedPerm, Arm64.Memory.perm, h, held, outside, Arm64.Perm.rwx]

theorem borrowed_permissions (scope : BorrowScope) (m : Memory) : ScopedPermissions scope (borrowedMemory scope m) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p h
  · rw [read_flag] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [execute_flag] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [write_flag] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2

theorem borrowed_cells {scope : BorrowScope} (m : Memory)
    (noSharedWrite : ∀ p, scope.protected p → ¬scope.exclusive p → ((m.perm p).w && !(m.perm p).x) = false) :
    SameCellsOn scope.protected (borrowedMemory scope m) m := by
  intro p held
  cases h : m.cells p with
  | none => simp [borrowedMemory, h]
  | some c =>
    rcases c with ⟨perm, byte⟩
    cases perm with
    | none => simp [borrowedMemory, borrowedPerm, h, held]
    | some flags =>
      by_cases owned : scope.exclusive p
      · simp [borrowedMemory, borrowedPerm, h, held, owned]
      · have noWrite := noSharedWrite p held owned
        rcases flags with ⟨r, w, x, lazy, anon⟩
        cases w <;> cases x <;> simp_all [borrowedMemory, borrowedPerm, Arm64.Memory.perm, Arm64.Perm.rwx]

theorem borrowed_cpu (scope : BorrowScope) (s : State) :
    CPUProjection (borrowedState scope s) = CPUProjection s := rfl

theorem read_byte_of_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p) :
    m.canRead p 1 = n.canRead p 1 := by
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, same]

theorem write_byte_of_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p) :
    m.canWrite p 1 = n.canWrite p 1 := by
  simp [Memory.canWrite, Memory.allPerm, Memory.perm, same]

end Crypto.Kzg.Domain.Qualified.Borrowing
