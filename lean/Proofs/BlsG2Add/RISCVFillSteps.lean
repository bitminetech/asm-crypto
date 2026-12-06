import Proofs.BlsG2Add.RISCVLoopPath

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 3600000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands DataOperand)

private theorem goes {s : CPU} {r : Reg} {d : Addr} {width : Nat}
    (zero : s.reg 0#5 = 0#64) :
    (scalar (.branch .ne r 0#5 d) width).step s =
      {s with pc := if s.reg r = 0#64 then s.pc+BitVec.ofNat 64 width else s.pc+d} := by
  by_cases done : s.reg r = 0#64 <;>
    simp [scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,zero,done,CPU.advance]

private theorem zero_body (s : CPU) :
    let t := execute (zeroCycle.take 3) s
    t.mem = s.mem.write64 (s.reg 30#5) 0 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧
    t.reg 7#5 = s.reg 7#5-1#64 ∧ t.reg 24#5 = s.reg 24#5 ∧ t.pc = s.pc+8#64 := by
  simp [zeroCycle,writeQ,imm,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc,BitVec.sub_eq_add_neg,show s.reg 0#5 = 0#64 from reg_zero s]

private theorem zero_end (s t : CPU)
    (h : t.mem = s.mem.write64 (s.reg 30#5) 0 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧
      t.reg 7#5 = s.reg 7#5-1#64 ∧ t.reg 24#5 = s.reg 24#5 ∧ t.pc = s.pc+8#64) :
    let out := (scalar (.branch .ne 7#5 0#5 (-8#64)) 4).step t
    out.mem = s.mem.write64 (s.reg 30#5) 0 ∧ out.reg 30#5 = s.reg 30#5+8#64 ∧
    out.reg 7#5 = s.reg 7#5-1#64 ∧ out.reg 24#5 = s.reg 24#5 ∧
    out.pc = if s.reg 7#5 = 1#64 then s.pc+12#64 else s.pc := by
  have done : t.reg 7#5 = 0#64 ↔ s.reg 7#5 = 1#64 := by rw [h.2.2.1]; bv_omega
  dsimp only
  rw [goes (reg_zero t)]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  change (if t.reg 7#5 = 0#64 then t.pc+4#64 else t.pc+(-8#64)) = _
  rw [h.2.2.2.2]
  by_cases last : s.reg 7#5 = 1#64
  · simp only [if_pos (done.mpr last),if_pos last,BitVec.add_assoc]
    rfl
  · simp only [if_neg (fun x => last (done.mp x)),if_neg last,BitVec.add_assoc]
    rw [show 8#64 + (-8#64) = 0#64 from rfl,BitVec.add_zero]

theorem zero_step (s : CPU) :
    let t := execute zeroCycle s
    t.mem = s.mem.write64 (s.reg 30#5) 0 ∧ t.reg 30#5 = s.reg 30#5+8#64 ∧
    t.reg 7#5 = s.reg 7#5-1#64 ∧ t.reg 24#5 = s.reg 24#5 ∧
    t.pc = if s.reg 7#5 = 1#64 then s.pc+12#64 else s.pc := by
  have parts : zeroCycle = zeroCycle.take 3 ++ [scalar (.branch .ne 7#5 0#5 (-8#64)) 4] := rfl
  dsimp only
  rw [parts,execute_append]
  exact zero_end s _ (zero_body s)

def twinWrite (s : CPU) : Crypto.RISCV64.Memory :=
  let v := s.mem.read64 (s.reg 14#5)
  (s.mem.write64 (s.reg 15#5) v).write64 (s.reg 15#5 + 96#64) v

private theorem write_reg (s : CPU) (m : Crypto.RISCV64.Memory) (r : Reg) : (s.write m).reg r = s.reg r := rfl

private theorem copy_body (s : CPU) :
    let t := execute (oneCycle.take 6) s
    t.mem = twinWrite s ∧ t.reg 14#5 = s.reg 14#5+8#64 ∧ t.reg 15#5 = s.reg 15#5+8#64 ∧
    t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = s.pc+12#64 := by
  simp [oneCycle,readQ,writeQ,imm,twinWrite,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    Crypto.RISCV64.Width.load,write_reg,reg_put,reg_advance,pc_put,pc_advance,
    BitVec.add_assoc,BitVec.sub_eq_add_neg]

private theorem copy_end (s t : CPU)
    (h : t.mem = twinWrite s ∧ t.reg 14#5 = s.reg 14#5+8#64 ∧ t.reg 15#5 = s.reg 15#5+8#64 ∧
      t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = s.pc+12#64) :
    let out := (scalar (.branch .ne 12#5 0#5 (-12#64)) 2).step t
    out.mem = twinWrite s ∧ out.reg 14#5 = s.reg 14#5+8#64 ∧ out.reg 15#5 = s.reg 15#5+8#64 ∧
    out.reg 12#5 = s.reg 12#5-1#64 ∧ out.pc = if s.reg 12#5 = 1#64 then s.pc+14#64 else s.pc := by
  have done : t.reg 12#5 = 0#64 ↔ s.reg 12#5 = 1#64 := by rw [h.2.2.2.1]; bv_omega
  dsimp only
  rw [goes (reg_zero t)]
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  change (if t.reg 12#5 = 0#64 then t.pc+2#64 else t.pc+(-12#64)) = _
  rw [h.2.2.2.2]
  by_cases last : s.reg 12#5 = 1#64
  · simp only [if_pos (done.mpr last),if_pos last,BitVec.add_assoc]
    rfl
  · simp only [if_neg (fun x => last (done.mp x)),if_neg last,BitVec.add_assoc]
    rw [show 12#64 + (-12#64) = 0#64 from rfl,BitVec.add_zero]

theorem copy_step (s : CPU) :
    let t := execute oneCycle s
    t.mem = twinWrite s ∧ t.reg 14#5 = s.reg 14#5+8#64 ∧ t.reg 15#5 = s.reg 15#5+8#64 ∧
    t.reg 12#5 = s.reg 12#5-1#64 ∧ t.pc = if s.reg 12#5 = 1#64 then s.pc+14#64 else s.pc := by
  have parts : oneCycle = oneCycle.take 6 ++ [scalar (.branch .ne 12#5 0#5 (-12#64)) 2] := rfl
  dsimp only
  rw [parts,execute_append]
  exact copy_end s _ (copy_body s)

end Crypto.BlsG2Add.RISCV64
