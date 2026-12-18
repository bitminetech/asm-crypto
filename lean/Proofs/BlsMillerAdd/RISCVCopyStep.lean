import Proofs.BlsMillerAdd.RISCVCode
import Proofs.BlsMiller.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_write reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append)
open Crypto.BlsMiller.RISCV64 (Cycle)

private theorem goes {s : CPU} {r : Reg} {d : Addr} {width : Nat}
    (zero : s.reg 0#5 = 0#64) :
    (scalar (.branch .ne r 0#5 d) width).step s =
      {s with pc := if s.reg r = 0#64 then s.pc+BitVec.ofNat 64 width else s.pc+d} := by
  by_cases done : s.reg r = 0#64 <;>
    simp [scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,zero,done,CPU.advance]

private theorem copy_body (s : CPU) :
    let t := execute (copyCycle.take 5) s
    t.mem = s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5)) ∧ t.reg 11#5 = s.reg 11#5+8#64 ∧ t.reg 10#5 = s.reg 10#5+8#64 ∧
    t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = s.pc+10#64 := by
  simp [copyCycle,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    Crypto.RISCV64.Width.load,reg_write,reg_put,reg_advance,pc_put,pc_advance,
    BitVec.add_assoc,BitVec.sub_eq_add_neg]

private theorem copy_end (s t : CPU)
    (h : t.mem = s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5)) ∧ t.reg 11#5 = s.reg 11#5+8#64 ∧ t.reg 10#5 = s.reg 10#5+8#64 ∧
      t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = s.pc+10#64) :
    let out := (scalar (.branch .ne 12#5 0#5 (-10#64)) 2).step t
    out.mem = s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5)) ∧ out.reg 11#5 = s.reg 11#5+8#64 ∧ out.reg 10#5 = s.reg 10#5+8#64 ∧
    out.reg 12#5 = s.reg 12#5-1#64 ∧ out.pc = if s.reg 12#5 = 1#64 then s.pc+12#64 else s.pc := by
  have done : t.reg 12#5 = 0#64 ↔ s.reg 12#5 = 1#64 := by rw [h.2.2.2.1]; bv_omega
  dsimp only
  rw [goes (reg_zero t)]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  change (if t.reg 12#5 = 0#64 then t.pc+2#64 else t.pc+(-10#64)) = _
  rw [h.2.2.2.2]
  by_cases last : s.reg 12#5 = 1#64
  · simp only [if_pos (done.mpr last),if_pos last,BitVec.add_assoc]
    rfl
  · simp only [if_neg (fun x => last (done.mp x)),if_neg last,BitVec.add_assoc]
    rw [show 10#64 + (-10#64) = 0#64 from rfl,BitVec.add_zero]

theorem copy_step (s : CPU) :
    let t := execute copyCycle s
    t.mem = s.mem.write64 (s.reg 10#5) (s.mem.read64 (s.reg 11#5)) ∧ t.reg 11#5 = s.reg 11#5+8#64 ∧ t.reg 10#5 = s.reg 10#5+8#64 ∧
    t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = if s.reg 12#5 = 1#64 then s.pc+12#64 else s.pc := by
  have parts : copyCycle = copyCycle.take 5 ++ [scalar (.branch .ne 12#5 0#5 (-10#64)) 2] := rfl
  dsimp only
  rw [parts,execute_append]
  exact copy_end s _ (copy_body s)

def transfer : Cycle := ⟨copyCycle, 11, 10, 12, 12⟩

theorem transfer_correct : transfer.correct := copy_step

#print axioms copy_step
#print axioms transfer_correct

end Crypto.BlsMillerAdd.RISCV64
