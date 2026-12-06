import Proofs.Ed25519PublicKey.RISCV64NativePath
import Proofs.X25519Invert.RISCV64Linked

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)
open Crypto.RISCV64.SailPort

theorem NativeOp.accesses_agree {P : Addr → Prop} {s t : CPU}
    (op : NativeOp) (agreement : BorrowAgreement P s t) : op.accesses s = op.accesses t := by
  cases op with
  | core op => exact op.accesses_agree agreement
  | orImmediate => simp only [NativeOp.accesses, agreement.pc]

theorem NativeOp.step_agrees {P : Addr → Prop} {s t : CPU}
    (op : NativeOp) (agreement : BorrowAgreement P s t)
    (within : ∀ a ∈ op.accesses s, a.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | core op => exact op.step_agrees agreement within
  | orImmediate dst src imm =>
    have source : s.reg src = t.reg src := by unfold CPU.reg; rw [agreement.registers]
    exact ⟨by simp only [NativeOp.step, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agreement.pc],
      by simp only [NativeOp.step, CPU.put, CPU.advance, agreement.registers, source], agreement.memory⟩

theorem NativeOp.permissions (op : NativeOp) (s : CPU) (p : Addr) :
    (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | core op => exact op.permissions s p
  | orImmediate => rfl

theorem NativeOp.protected_cell (op : NativeOp) (s : CPU) (p : Addr)
    (permitted : (op.accesses s).all (Access.permitted s.mem) = true)
    (readOnly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op => exact op.protected_cell s p permitted readOnly
  | orImmediate => rfl

inductive PermittedNativeTrace : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : PermittedNativeTrace s [] s
  | step {s out events} (op : NativeOp) :
    (op.accesses s).all (Access.permitted s.mem) = true →
    PermittedNativeTrace (op.step s) events out →
    PermittedNativeTrace s (op.accesses s :: events) out

theorem PermittedNativeTrace.borrowed {scope : BorrowScope} {s out events}
    (path : PermittedNativeTrace s events out) (rights : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | step op allowed rest ih =>
    intro e present a h
    rcases List.mem_cons.mp present with rfl | tail
    · exact permitted_access_borrow rights a (List.all_eq_true.mp allowed a h)
    · exact ih (rights.preserved (op.permissions _)) e tail a h

theorem PermittedNativeTrace.readOnly {s out events} (path : PermittedNativeTrace s events out)
    (p : Addr) (readOnly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | step op allowed rest ih =>
    have next := ih (by simpa only [op.permissions] using readOnly)
    exact next.trans (op.protected_cell _ p allowed readOnly)

end Crypto.Ed25519.PublicKey.RISCV64
