import Proofs.AES128GHASH.RISCV64.Fragment
import Proofs.AES128CTR.RISCV64Linked

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)

theorem GhashOp.accesses_agree {P : Addr → Prop} {s t : CPU} (op : GhashOp)
    (agree : BorrowAgreement P s t) : op.accesses s = op.accesses t := by
  cases op with
  | aes op => exact op.accesses_agree agree
  | mask => simp only [GhashOp.accesses, agree.pc]

theorem GhashOp.step_agrees {P : Addr → Prop} {s t : CPU} (op : GhashOp)
    (agree : BorrowAgreement P s t) (inside : ∀ a ∈ op.accesses s, a.Within P) :
    BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | aes op => exact op.step_agrees agree inside
  | mask =>
    have source : s.reg 14#5 = t.reg 14#5 := by unfold CPU.reg; rw [agree.registers]
    exact ⟨by simp only [GhashOp.step, execMask, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, agree.pc],
      by simp only [GhashOp.step, execMask, CPU.put, CPU.advance, agree.registers, source], agree.memory⟩

theorem GhashOp.permissions (op : GhashOp) (s : CPU) (p : Addr) :
    (op.step s).mem.perm p = s.mem.perm p := by
  cases op with
  | aes op => exact op.permissions s p
  | mask => rfl

theorem GhashOp.protected_cell (op : GhashOp) (s : CPU) (p : Addr)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (unwritable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | aes op => exact op.protected_cell s p allowed unwritable
  | mask => rfl

#print axioms GhashOp.step_agrees
end AES128GHASH.RV64
