import Proofs.BlsMillerAdd.RISCVCode
import Proofs.BlsMillerAdd.Staging
import Proofs.BlsG2Add.RISCVLinked

set_option autoImplicit false
set_option maxRecDepth 16000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMillerAdd.Image
open Crypto.RISCV64 (CPU Addr reg_put reg_advance reg_zero pc_put pc_advance memory_put memory_advance)
open Crypto.Poly1305.RISCV64 (execute scalar)

def sumEntry (s : CPU) := sumCall.step (execute sumArgs s)

private theorem put_address (s : CPU) (d r : Crypto.RISCV64.Reg) (n : Nat) :
    (ptr d r n).step s = (s.advance (ptr d r n).width).put d (s.reg r + BitVec.ofNat 64 n) := by
  rw [ptr]
  split
  · rename_i h
    subst n
    change (s.advance 2).put d (s.reg 0 + s.reg r) = (s.advance 2).put d (s.reg r + 0)
    rw [reg_zero]
    simp
  · rfl

private theorem jump (v : CPU) (d : Addr) :
      ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).pc = v.pc + d ∧
      ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).reg 1 = v.pc + 4#64 ∧
      ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).reg 10 = v.reg 10#5 ∧ ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).reg 11 = v.reg 11#5 ∧
      ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).reg 12 = v.reg 12#5 ∧ ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).reg 2 = v.reg 2#5 ∧
      ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).mem = v.mem := by
    have registers (r : Crypto.RISCV64.Reg) : ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).reg r = (v.put 1#5 (v.pc + 4#64)).reg r := by
      have same : ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).regs = (v.put 1#5 (v.pc + 4#64)).regs := rfl
      unfold CPU.reg
      rw [same]
    have result : ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).pc = v.pc + d := rfl
    have same : ((Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 d))).step v).mem = v.mem := rfl
    refine ⟨result, ?_, ?_, ?_, ?_, ?_, same⟩
    all_goals
      rw [registers]
      simp [reg_put]

theorem sum_entry (base : Addr) (s initial : CPU)
    (p : Pointers (locations initial) s) (pc : s.pc = base + 286#64) :
    let t := sumEntry s
    let l := locations initial
    let a := BlsG2Add.RISCV64.layout t
    t.pc = base + BitVec.ofInt 64 riscvG2AddDelta ∧ t.reg 1 = base + 298#64 ∧
    a.first = l.work + 288#64 ∧ a.second = l.work ∧ a.destination = l.t ∧
    t.mem = s.mem ∧ BlsG2Add.RISCV64.stack t = l.spill := by
  let u := execute sumArgs s
  have cursor : u.pc = base + 294#64 := by
    change s.pc + 4#64 + 2#64 + 2#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have args : u.reg 10#5 = (locations initial).work + 288#64 ∧
      u.reg 11#5 = (locations initial).work ∧ u.reg 12#5 = (locations initial).t ∧
      u.reg 2#5 = (locations initial).work ∧ u.mem = s.mem := by
    have work : s.reg 21#5 = (locations initial).work := p.work
    have point : s.reg 18#5 = (locations initial).t := p.point
    have sp : s.reg 2#5 = (locations initial).work := p.sp
    simp only [u, sumArgs, execute, List.foldl_cons, List.foldl_nil, put_address]
    simp [reg_put, reg_advance, work, point, sp]
  change (sumCall.step u).pc = _ ∧ (sumCall.step u).reg 1 = _ ∧
    (sumCall.step u).reg 10 = _ ∧ (sumCall.step u).reg 11 = _ ∧ (sumCall.step u).reg 12 = _ ∧
    (sumCall.step u).mem = _ ∧ BlsG2Add.RISCV64.stack (sumCall.step u) = _
  clear_value u
  obtain ⟨x,y,out,stack,mem⟩ := args
  have run := jump u (BitVec.ofInt 64 (riscvG2AddDelta - 294))
  rw [← show sumCall = Crypto.Poly1305.RISCV64.Op.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvG2AddDelta - 294)))) from rfl] at run
  obtain ⟨target, back, rx, ry, ro, sp, same⟩ := run
  refine ⟨?_, ?_, rx.trans x, ry.trans y, ro.trans out, same.trans mem, ?_⟩
  · rw [target, cursor]
    simp [riscvG2AddDelta, BitVec.add_assoc]
  · rw [back, cursor]
    simp [BitVec.add_assoc]
  · unfold BlsG2Add.RISCV64.stack
    rw [sp, stack]
    simp [locations, BitVec.sub_sub]

#print axioms sum_entry

end Crypto.BlsMillerAdd.RISCV64
