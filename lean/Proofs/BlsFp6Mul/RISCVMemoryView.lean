import Proofs.BlsFp6Mul.RISCVLinked
import Proofs.HMACSHA256.RISCV64Borrowing

namespace Crypto.BlsFp6Mul.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory Width Access)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Classical

noncomputable def restrictPerm (scope : BorrowScope) (p : Addr)
    (perm : Option Arm64.Perm) : Option Arm64.Perm :=
  if scope.protected p then
    perm.map fun flags => { flags with w := flags.w && decide (scope.exclusive p) }
  else none

/-- Keep the values of all physical bytes and intersect the grants with the current call's scope. -/
noncomputable def restrictMem (scope : BorrowScope) (m : Memory) : Memory :=
  ⟨fun p => (m.cells p).map fun (perm, byte) => (restrictPerm scope p perm, byte)⟩

noncomputable def view (scope : BorrowScope) (s : CPU) : CPU := s.write (restrictMem scope s.mem)

@[simp] theorem restricted_read8 (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).read8 p = m.read8 p := by
  unfold restrictMem Arm64.Memory.read8
  cases h : m.cells p <;> simp [h]

@[simp] theorem restricted_read32 (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).read32 p = m.read32 p := by
  simp only [Arm64.Memory.read32, restricted_read8]

@[simp] theorem restricted_read64 (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, restricted_read8]

theorem restrict_write8 (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v := by
  ext q
  by_cases eq : q = p
  · subst q
    simp only [restrictMem, Arm64.Memory.write8, if_pos rfl, Option.map_some, Arm64.Memory.rawPerm]
    unfold restrictPerm
    split <;> rename_i held
    all_goals
      cases h : m.cells p with
      | none => simp [h, held]
      | some pair => rcases pair with ⟨perm, old⟩; cases perm <;> simp [h, held]
  · simp [restrictMem, Arm64.Memory.write8, eq]

@[simp] theorem restrict_write32 (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 32) :
    restrictMem scope (m.write32 p v) = (restrictMem scope m).write32 p v := by
  simp only [Arm64.Memory.write32, restrict_write8]

@[simp] theorem restrict_write64 (scope : BorrowScope) (m : Memory) (p : Addr) (v : BitVec 64) :
    restrictMem scope (m.write64 p v) = (restrictMem scope m).write64 p v := by
  simp only [Arm64.Memory.write64, restrict_write8]

private theorem scoped_read (scope : BorrowScope) (m : Memory) (p : Addr) :
    ((restrictMem scope m).perm p).r = ((m.perm p).r && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_exec (scope : BorrowScope) (m : Memory) (p : Addr) :
    ((restrictMem scope m).perm p).x = ((m.perm p).x && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_write (scope : BorrowScope) (m : Memory) (p : Addr) :
    (((restrictMem scope m).perm p).w && !((restrictMem scope m).perm p).x) =
      (((m.perm p).w && !(m.perm p).x) && decide (scope.exclusive p)) := by
  by_cases holds : scope.protected p
  · cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;>
        simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx,
          Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · have outside : ¬scope.exclusive p := fun hit => holds (.inr hit)
    cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, outside, Arm64.Perm.rwx]

theorem restricted_scope (scope : BorrowScope) (m : Memory) : ScopedPermissions scope (restrictMem scope m) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p h
  · rw [scoped_read] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [scoped_exec] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [scoped_write] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2

private theorem scoped_lazy (scope : BorrowScope) (m : Memory) (p : Addr) :
    (restrictMem scope m).isLazyFree p = (m.isLazyFree p && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.isLazyFree, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.isLazyFree, h, holds]

private theorem restricted_lazy_range {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).allNoLazyFree p n = m.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : scope.protected p := by simpa using held 0 (by omega)
    have rest : ∀ i < n, scope.protected (p + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held (1 + i) (by omega)
    simp only [Arm64.Memory.allNoLazyFree, scoped_lazy, first, decide_true, Bool.and_true, ih rest]

theorem restricted_read {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canRead p n = m.canRead p n := by
  have eq : (restrictMem scope m).allPerm (·.r) p n = m.allPerm (·.r) p n := by
    apply Bool.eq_iff_iff.mpr
    simp only [allPerm_true_iff, scoped_read, Bool.and_eq_true]
    exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩
  simp only [Arm64.Memory.canRead, eq, restricted_lazy_range held]

theorem restricted_write {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.exclusive (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canWrite p n = m.canWrite p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, scoped_write, Bool.and_eq_true]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩

theorem restricted_exec {scope : BorrowScope} {m : Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canExec p n = m.canExec p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canExec, allPerm_true_iff, scoped_exec, Bool.and_eq_true]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩

end Crypto.BlsFp6Mul.RISCV64
