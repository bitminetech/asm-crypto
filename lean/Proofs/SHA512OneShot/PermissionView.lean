import Proofs.Keccak256.LogicalMemory
import Proofs.ARM64.ImportedFetchMemory
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.SHA512OneShot

open Crypto.Baseline Crypto.ARM64.Imported

/-- Use the borrowed permission map for the proof, retaining the caller's live byte values. -/
abbrev memoryView (policy : Address → Option Arm64.Perm) (mem : Arm64.Memory) : Arm64.Memory :=
  Arm64.Memory.ofFn mem.read8 policy

structure PermissionView (policy : Address → Option Arm64.Perm) (mem : Arm64.Memory) : Prop where
  read : ∀ p, (memoryView policy mem).canRead p 1 = true → mem.canRead p 1 = true
  write : ∀ p, (memoryView policy mem).canWrite p 1 = true → mem.canWrite p 1 = true
  exec : ∀ p, (memoryView policy mem).canExec p 1 = true → mem.canExec p 1 = true

theorem memoryView_write8 (policy : Address → Option Arm64.Perm)
    (stable : ∀ p, ∀ f ∈ policy p, f.lazyFree = false)
    (mem : Arm64.Memory) (p : Address) (byte : BitVec 8) :
    memoryView policy (mem.write8 p byte) = (memoryView policy mem).write8 p byte := by
  ext q
  by_cases h : q = p
  · subst q
    simp only [memoryView, Arm64.Memory.ofFn, Arm64.Memory.write8, if_pos rfl, Arm64.Memory.read8,
      Arm64.Memory.rawPerm]
    cases hp : policy p with
    | none => rfl
    | some f =>
      have noLazy := stable p f (by simp [hp])
      cases f
      simp_all
  · simp [memoryView, Arm64.Memory.ofFn, Arm64.Memory.write8, Arm64.Memory.read8, h]

theorem memoryView_perm_copy (policy : Address → Option Arm64.Perm)
    (a b : Arm64.Memory) (p : Address) :
    (memoryView policy a).perm p = (memoryView policy b).perm p := by
  simp only [memoryView, Arm64.Memory.perm, Arm64.Memory.ofFn]
  cases policy p <;> rfl

theorem logical_policy_stable (memory : Crypto.Keccak256.CallMemory)
    (message : Crypto.Reference.ByteList) (p : Address) (f : Arm64.Perm)
    (member : f ∈ Crypto.Keccak256.logicalPermission memory message p) : f.lazyFree = false := by
  unfold Crypto.Keccak256.logicalPermission at member
  repeat' split at member
  all_goals simp [Arm64.Perm.rx, Arm64.Perm.ro, Arm64.Perm.rw] at member
  all_goals subst f; rfl

theorem policy_stable (mem : Arm64.Memory) (p : Address) (f : Arm64.Perm)
    (member : f ∈ mem.perm p) : f.lazyFree = false := by
  unfold Arm64.Memory.perm at member
  split at member
  · simp only [Option.mem_def, Option.some.injEq] at member
    subst f
    rfl
  · contradiction

private theorem read_byte_of_range (mem : Arm64.Memory) (base : Address) (n : Nat)
    (valid : mem.canRead base n = true) (i : Nat) (inside : i < n) :
    mem.canRead (base + BitVec.ofNat 64 i) 1 = true := by
  induction n generalizing base i with
  | zero => omega
  | succ n ih =>
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at valid
    cases i with
    | zero =>
      simpa only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Bool.and_true, Bool.and_eq_true] using And.intro valid.1.1 valid.2.1
    | succ i =>
      have tail : mem.canRead (base + 1#64) n = true := by simpa only [Arm64.Memory.canRead, Bool.and_eq_true] using And.intro valid.1.2 valid.2.2
      have address : base + BitVec.ofNat 64 (i + 1) = base + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl]
        ac_rfl
      rw [address]
      exact ih _ tail i (by omega)

theorem permissionView_read {policy : Address → Option Arm64.Perm} {mem : Arm64.Memory}
    (admitted : PermissionView policy mem) {base : Address} {n : Nat}
    (valid : (memoryView policy mem).canRead base n = true) : mem.canRead base n = true :=
  caller_read_of_bytes mem base n (fun i hi => admitted.read _ (read_byte_of_range _ _ _ valid i hi))

theorem permissionView_write {policy : Address → Option Arm64.Perm} {mem : Arm64.Memory}
    (admitted : PermissionView policy mem) {base : Address} {n : Nat}
    (valid : (memoryView policy mem).canWrite base n = true) : mem.canWrite base n = true := by
  apply (allPerm_true_iff ..).mpr
  intro i hi
  have bits := (allPerm_true_iff ..).mp valid i hi
  simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] using
    (admitted.write _ (by simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] using bits))

theorem permissionView_exec {policy : Address → Option Arm64.Perm} {mem : Arm64.Memory}
    (admitted : PermissionView policy mem) {base : Address} {n : Nat}
    (valid : (memoryView policy mem).canExec base n = true) : mem.canExec base n = true := by
  apply (allPerm_true_iff ..).mpr
  intro i hi
  have bit := (allPerm_true_iff ..).mp valid i hi
  simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true] using
    (admitted.exec _ (by simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true] using bit))

theorem read_one_of_cell {a b : Arm64.Memory} {p : Address} (same : a.cells p = b.cells p) :
    a.canRead p 1 = b.canRead p 1 := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_true,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, same]

theorem write_one_of_cell {a b : Arm64.Memory} {p : Address} (same : a.cells p = b.cells p) :
    a.canWrite p 1 = b.canWrite p 1 := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, Arm64.Memory.perm, same]

theorem exec_one_of_cell {a b : Arm64.Memory} {p : Address} (same : a.cells p = b.cells p) :
    a.canExec p 1 = b.canExec p 1 := by
  simp only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true, Arm64.Memory.perm, same]

theorem permissionView_transport {policy : Address → Option Arm64.Perm} {a b : Arm64.Memory}
    (grants : PermissionView policy a) (same : ∀ p, a.perm p = b.perm p)
    (readable : ∀ p, a.canRead p 1 = true → b.canRead p 1 = true) :
    PermissionView policy b := by
  have policyRead (p : Address) : (memoryView policy b).canRead p 1 = (memoryView policy a).canRead p 1 := by
    simp only [memoryView, Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree]
    cases policy p <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    exact readable p (grants.read p ((policyRead p) ▸ h))
  · intro p h
    have before := grants.write p (by
      cases e : policy p <;> simpa only [e, memoryView, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.ofFn,
        Arm64.Memory.perm] using h)
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, ← same p] using before
  · intro p h
    have before := grants.exec p (by
      cases e : policy p <;> simpa only [e, memoryView, Arm64.Memory.canExec, Arm64.Memory.allPerm, Arm64.Memory.ofFn,
        Arm64.Memory.perm] using h)
    simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, ← same p] using before

theorem permissionView_env {scope : BorrowScope} {policy : Address → Option Arm64.Perm} {a b : Arm64.Memory}
    (grants : PermissionView policy a) (cells : SameCellsOn scope.protected a b)
    (readGrant : ∀ p, (memoryView policy a).canRead p 1 = true → scope.protected p)
    (writeGrant : ∀ p, (memoryView policy a).canWrite p 1 = true → scope.protected p)
    (execGrant : ∀ p, (memoryView policy a).canExec p 1 = true → scope.protected p) :
    PermissionView policy b := by
  have readShape (p : Address) : (memoryView policy b).canRead p 1 = (memoryView policy a).canRead p 1 := by
    simp only [memoryView, Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree]
    cases policy p <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    have h := (readShape p) ▸ h
    exact (read_one_of_cell (cells p (readGrant p h))) ▸ grants.read p h
  · intro p h
    have same : (memoryView policy a).canWrite p 1 = true := by
      cases e : policy p <;> simpa only [e, memoryView, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.ofFn,
        Arm64.Memory.perm] using h
    exact (write_one_of_cell (cells p (writeGrant p same))) ▸ grants.write p same
  · intro p h
    have same : (memoryView policy a).canExec p 1 = true := by
      cases e : policy p <;> simpa only [e, memoryView, Arm64.Memory.canExec, Arm64.Memory.allPerm, Arm64.Memory.ofFn,
        Arm64.Memory.perm] using h
    exact (exec_one_of_cell (cells p (execGrant p same))) ▸ grants.exec p same

end Crypto.SHA512OneShot
