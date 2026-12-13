import Proofs.HMACSHA256.ARM64Scheduling
import Proofs.HMACSHA256.RISCV64Borrowing

namespace Crypto.Poly1305

open Crypto.Baseline
open Crypto.ARM64.Imported (allPerm_true_iff)

open Classical in
/-- A proof-local view. Keep values at every address, preserve the borrowed
read and execution grants, and restrict writes to exclusive bytes. -/
noncomputable def blocksPermissionView (scope : BorrowScope) (memory : Arm64.Memory) : Arm64.Memory :=
  ⟨fun p => (memory.cells p).map fun (grant, byte) =>
    (if scope.protected p then
      grant.map fun g => if scope.exclusive p then g else {g with w := false}
     else none, byte)⟩

@[simp] theorem blocksView_read8 (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    (blocksPermissionView scope m).read8 p = m.read8 p := by
  cases eq : m.cells p with
  | none => simp [blocksPermissionView, Arm64.Memory.read8, eq]
  | some cell => cases cell; simp [blocksPermissionView, Arm64.Memory.read8, eq]

@[simp] theorem blocksView_read64 (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    (blocksPermissionView scope m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, blocksView_read8]

private theorem blocksView_grants (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    let masked := blocksPermissionView scope m
    (scope.protected p → (masked.perm p).r = (m.perm p).r ∧ (masked.perm p).x = (m.perm p).x ∧
      masked.isLazyFree p = m.isLazyFree p) ∧
    (scope.exclusive p → masked.cells p = m.cells p) ∧
    ((masked.perm p).r = true → scope.protected p) ∧
    ((masked.perm p).x = true → scope.protected p) ∧
    (((masked.perm p).w && !(masked.perm p).x) = true → scope.exclusive p) := by
  by_cases exclusive : scope.exclusive p
  · have inside : scope.protected p := .inr exclusive
    simp [blocksPermissionView, Arm64.Memory.perm, Arm64.Memory.isLazyFree, inside, exclusive]
  · by_cases inside : scope.protected p
    · cases eq : m.cells p with
      | none => simp [blocksPermissionView, Arm64.Memory.perm, Arm64.Memory.isLazyFree, inside, exclusive, eq]
      | some cell =>
        rcases cell with ⟨grant, value⟩
        cases grant <;>
          simp [blocksPermissionView, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Perm.rwx,
            Option.r, Option.w, Option.x, inside, exclusive, eq]
    · cases eq : m.cells p with
      | none => simp [blocksPermissionView, Arm64.Memory.perm, inside, exclusive, eq]
      | some cell => simp [blocksPermissionView, Arm64.Memory.perm, inside, exclusive, eq]

theorem blocksView_read (scope : BorrowScope) (m : Arm64.Memory) (p : Address)
    (inside : scope.protected p) (grant : m.canRead p 1 = true) :
    (blocksPermissionView scope m).canRead p 1 = true := by
  have same := (blocksView_grants scope m p).1 inside
  simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, same.1, same.2.2] using grant

theorem blocksView_write (scope : BorrowScope) (m : Arm64.Memory) (p : Address)
    (owned : scope.exclusive p) (grant : m.canWrite p 1 = true) :
    (blocksPermissionView scope m).canWrite p 1 = true := by
  have same := (blocksView_grants scope m p).2.1 owned
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.perm, same] using grant

theorem blocksView_canRead (scope : BorrowScope) (m : Arm64.Memory) (p : Address) (n : Nat)
    (inside : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) (grant : m.canRead p n = true) :
    (blocksPermissionView scope m).canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have cell := (blocksView_grants scope m p).1 (by simpa using inside 0 (by omega))
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at grant ⊢
    rw [cell.1, cell.2.2]
    have rest := ih (p + 1#64) (by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inside (1 + i) (by omega)) (by
      simpa only [Arm64.Memory.canRead, Bool.and_eq_true] using And.intro grant.1.2 grant.2.2)
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at rest
    exact ⟨⟨grant.1.1, rest.1⟩, grant.2.1, rest.2⟩

theorem blocksView_canWrite (scope : BorrowScope) (m : Arm64.Memory) (p : Address) (n : Nat)
    (inside : ∀ i < n, scope.exclusive (p + BitVec.ofNat 64 i)) (grant : m.canWrite p n = true) :
    (blocksPermissionView scope m).canWrite p n = true := by
  simp only [Arm64.Memory.canWrite, allPerm_true_iff] at grant ⊢
  intro i hi
  have same := (blocksView_grants scope m _).2.1 (inside i hi)
  simpa only [Arm64.Memory.perm, same] using grant i hi

theorem blocksView_exec (scope : BorrowScope) (m : Arm64.Memory) (p : Address) (n : Nat)
    (inside : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) (grant : m.canExec p n = true) :
    (blocksPermissionView scope m).canExec p n = true := by
  simp only [Arm64.Memory.canExec, allPerm_true_iff] at grant ⊢
  intro i hi
  rw [((blocksView_grants scope m _).1 (inside i hi)).2.1]
  exact grant i hi

theorem blocksView_permission {scope : BorrowScope} {m : Arm64.Memory} {p : Address}
    (held : scope.protected p) (code : m.perm p = some Arm64.Perm.rx) :
    (blocksPermissionView scope m).perm p = some Arm64.Perm.rx ∧
    (blocksPermissionView scope m).isLazyFree p = m.isLazyFree p := by
  refine ⟨?_, ((blocksView_grants scope m p).1 held).2.2⟩
  by_cases exclusive : scope.exclusive p
  · unfold Arm64.Memory.perm
    rw [(blocksView_grants scope m p).2.1 exclusive]
    exact code
  · cases eq : m.cells p with
    | none => simp [Arm64.Memory.perm, eq] at code
    | some cell =>
      rcases cell with ⟨permission, value⟩
      cases permission with
      | none => simp [Arm64.Memory.perm, eq] at code
      | some grant =>
        have old : grant.rwx = Arm64.Perm.rx := by simpa [Arm64.Memory.perm, eq] using code
        have effect : ({grant with w := false} : Arm64.Perm).rwx = Arm64.Perm.rx := by
          cases grant
          simp_all [Arm64.Perm.rwx, Arm64.Perm.rx]
        simp [blocksPermissionView, Arm64.Memory.perm, eq, held, exclusive, effect]

theorem blocksView_arm {scope : BorrowScope} {m : Arm64.Memory} :
    Crypto.HMACSHA256.ARM64.ScopedPermissions scope (blocksPermissionView scope m) :=
  ⟨fun p => (blocksView_grants scope m p).2.2.1, fun p => (blocksView_grants scope m p).2.2.2.1,
    fun p => (blocksView_grants scope m p).2.2.2.2⟩

theorem blocksView_rv {scope : BorrowScope} {m : Arm64.Memory} :
    Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (blocksPermissionView scope m) :=
  ⟨fun p => (blocksView_grants scope m p).2.2.1, fun p => (blocksView_grants scope m p).2.2.2.1,
    fun p => (blocksView_grants scope m p).2.2.2.2⟩

end Crypto.Poly1305
