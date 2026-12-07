
import Proofs.Ed25519PublicKey.RISCV64ReboundValues
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (OperandMemory)
open Crypto.ARM64.Imported (allPerm_true_iff caller_read_of_bytes)

structure PhysicalGrants (view physical : Arm64.Memory) : Prop where
  read : ∀ p, (view.perm p).r = true → physical.canRead p 1 = true
  write : ∀ p, ((view.perm p).w && !(view.perm p).x) = true →
    ((physical.perm p).w && !(physical.perm p).x) = true
  exec : ∀ p, (view.perm p).x = true → (physical.perm p).x = true

private theorem PhysicalGrants.canRead {view physical : Arm64.Memory} (h : PhysicalGrants view physical)
    (p : Addr) (n : Nat) (allowed : view.canRead p n = true) : physical.canRead p n = true := by
  apply caller_read_of_bytes
  intro j inside
  exact h.read _ ((allPerm_true_iff _ _ _ _).mp (Bool.and_eq_true_iff.mp allowed).1 j inside)

private theorem PhysicalGrants.canWrite {view physical : Arm64.Memory} (h : PhysicalGrants view physical)
    (p : Addr) (n : Nat) (allowed : view.canWrite p n = true) : physical.canWrite p n = true :=
  (allPerm_true_iff _ _ _ _).mpr (fun j inside => h.write _ ((allPerm_true_iff _ _ _ _).mp allowed j inside))

private theorem PhysicalGrants.canExec {view physical : Arm64.Memory} (h : PhysicalGrants view physical)
    (p : Addr) (n : Nat) (allowed : view.canExec p n = true) : physical.canExec p n = true :=
  (allPerm_true_iff _ _ _ _).mpr (fun j inside => h.exec _ ((allPerm_true_iff _ _ _ _).mp allowed j inside))

private theorem PhysicalGrants.permits {view physical : Arm64.Memory} (h : PhysicalGrants view physical)
    (a : Access) (allowed : a.permitted view = true) : a.permitted physical = true := by
  cases a with
  | fetch p n => exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp allowed).1, h.canExec p n (Bool.and_eq_true_iff.mp allowed).2⟩
  | read p w =>
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp allowed).1, h.canRead p w.bytes (Bool.and_eq_true_iff.mp allowed).2⟩
  | write p w =>
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp allowed).1, h.canWrite p w.bytes (Bool.and_eq_true_iff.mp allowed).2⟩

private theorem keepsReadable (op : NativeOp) (s : CPU) (p : Addr) (n : Nat)
    (before : s.mem.canRead p n = true) : (op.step s).mem.canRead p n = true := by
  cases op with
  | orImmediate => exact before
  | core op =>
    cases op with
    | shiftRight => exact before
    | core op =>
      cases op with
      | core op => exact (Crypto.Poly1305.RISCV64.Op.memory_grants op s p n).2 before
      | branchNonnegative r d =>
        change (if 0 ≤ (s.reg r).toInt then {s with pc := s.pc + d} else s.advance 4).mem.canRead p n = true
        split <;> exact before
      | _ => exact before

private theorem PhysicalGrants.step {s t : CPU} (h : PhysicalGrants s.mem t.mem)
    (op : NativeOp) : PhysicalGrants (op.step s).mem (op.step t).mem := by
  constructor
  · intro p allowed
    exact keepsReadable op t p 1 (h.read p (by simpa only [op.permissions] using allowed))
  · intro p allowed
    simpa only [op.permissions] using h.write p (by simpa only [op.permissions] using allowed)
  · intro p allowed
    simpa only [op.permissions] using h.exec p (by simpa only [op.permissions] using allowed)

theorem BorrowedInstruction.physical {P Q : Addr → Prop} {s t : CPU} {op : NativeOp}
    (run : BorrowedInstruction P s op) (same : SameNativeValues s t)
    (grants : PhysicalGrants s.mem t.mem) (subset : ∀ p, P p → Q p) :
    BorrowedInstruction Q t op := by
  have obs := op.observations_agree same
  have operands : OperandMemory t (op.accesses t) := by
    rw [← obs]
    exact ⟨List.all_eq_true.mpr (fun a here => grants.permits a
      (List.all_eq_true.mp run.permitted.permitted a here)), run.permitted.placed⟩
  refine ⟨?_, ?_, ?_, operands, ?_, run.valid⟩
  · intro j inside
    rw [← same.pc]
    exact subset _ (run.code j inside)
  · rw [← same.pc]
    exact ⟨run.fetch.1, run.fetch.2.1, grants.canExec _ 4 run.fetch.2.2⟩
  · intro machine profile
    rw [← same.fetch]
    exact run.decoded machine profile
  · intro a seen j inside
    exact subset _ (run.within a (obs ▸ seen) j inside)

theorem BorrowedSailTrace.physical {P Q : Addr → Prop} {s t out : CPU} {events}
    (run : BorrowedSailTrace P s events out) (same : SameNativeValues s t)
    (grants : PhysicalGrants s.mem t.mem) (subset : ∀ p, P p → Q p) :
    ∃ physicalOut, BorrowedSailTrace Q t events physicalOut ∧ SameNativeValues out physicalOut := by
  induction run generalizing t with
  | nil => exact ⟨_, .nil _, same⟩
  | @step s out op events head tail ih =>
    obtain ⟨done, rest, values⟩ := ih (op.step_values same) (grants.step op)
    have this := head.physical same grants subset
    have joined : BorrowedSailTrace Q t (op.accesses t :: events) done := .step this rest
    exact ⟨done, (op.observations_agree same).symm ▸ joined, values⟩

end Crypto.Ed25519.PublicKey.RISCV64
