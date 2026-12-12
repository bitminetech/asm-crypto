import Proofs.BlsKeyValidate.X86Replay
import Proofs.BlsG1InSubgroup.X86Result

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsKeyValidate.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def compareStatus : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 0), 4⟩
def widenStatus : Instr := ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
def storeFlag : Instr := ⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax), 4⟩
def clearStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩

def publishState (s : Cpu) : Cpu := execute publish s

structure Published (s : Cpu) : Prop where
  memory : (publishState s).mem = s.mem.writeSize .q (s.regs.get .rbp)
    (if s.regs.get .rax = 0 then 1 else 0)
  stack : (publishState s).regs.get .rsp = s.regs.get .rsp
  pc : (publishState s).rip = s.rip + 19#64
  status : (publishState s).regs.get .rax = 0
  live : (publishState s).ms = none

private theorem compare_zero (s : Cpu) (live : s.ms = none) :
    (step compareStatus s).flags.zf = (s.regs.get .rax == 0) := by
  rw [compareStatus, step_cmp_reg_imm .q .rax _ live]
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Cpu.getReg, Value.isZero]

theorem publish_effect (s : Cpu) (live : s.ms = none) : Published s := by
  let a := step compareStatus s
  let b := step setStatus a
  let c := step widenStatus b
  let d := step storeFlag c
  have ha : a.ms = none := by
    change (step compareStatus s).ms = none
    rw [compareStatus, step_cmp_reg_imm .q .rax _ live]
    exact live
  have hb : b.ms = none := by
    change (step setStatus a).ms = none
    rw [setStatus, step_setcc_reg .e .rax ha]
    exact ha
  have hc : c.ms = none := by
    change (step widenStatus b).ms = none
    rw [widenStatus, step_movx .zero .d .b .rax .rax hb]
    exact hb
  have hd : d.ms = none := by
    change (step storeFlag c).ms = none
    rw [storeFlag, step_mov_mem_reg .q (fromReg .rbp 0) .rax hc rfl]
    exact hc
  have low : b.getReg .b .rax = if s.regs.get .rax = 0 then 1 else 0 := by
    change (step setStatus a).getReg .b .rax = _
    rw [setStatus, step_setcc_reg .e .rax ha]
    simp only [Cpu.getReg, Bool.false_eq_true, if_false, Regs.get_set_same, Value.trunc_writeView,
      Cc.eval, show a.flags.zf = _ from compare_zero s live, beq_iff_eq]
    split <;> rfl
  have word : c.regs.get .rax = if s.regs.get .rax = 0 then 1 else 0 := by
    change (step widenStatus b).regs.get .rax = _
    rw [widenStatus, step_movx .zero .d .b .rax .rax hb]
    simp only [Regs.get_set_same, low]
    split <;> rfl
  have same (r : GPR) (apart : r ≠ .rax) : c.regs.get r = s.regs.get r := by
    change (step widenStatus b).regs.get r = _
    rw [widenStatus, step_movx .zero .d .b .rax .rax hb, Regs.get_set_ne _ _ _ _ (Ne.symm apart)]
    change (step setStatus a).regs.get r = _
    rw [setStatus, step_setcc_reg .e .rax ha, Regs.get_set_ne _ _ _ _ (Ne.symm apart)]
    change (step compareStatus s).regs.get r = _
    rw [compareStatus, step_cmp_reg_imm .q .rax _ live]
  have mem : c.mem = s.mem := by
    change (step widenStatus b).mem = _
    rw [widenStatus, step_movx .zero .d .b .rax .rax hb]
    change (step setStatus a).mem = _
    rw [setStatus, step_setcc_reg .e .rax ha]
    change (step compareStatus s).mem = _
    rw [compareStatus, step_cmp_reg_imm .q .rax _ live]
  have pos : c.rip = s.rip + 10#64 := by
    change (step widenStatus b).rip = _
    rw [widenStatus, step_movx .zero .d .b .rax .rax hb]
    change (step setStatus a).rip + 3#64 = _
    rw [setStatus, step_setcc_reg .e .rax ha]
    change (step compareStatus s).rip + 3#64 + 3#64 = _
    rw [compareStatus, step_cmp_reg_imm .q .rax _ live]
    simp [BitVec.add_assoc]
  have last : publishState s = { d with regs := d.regs.set .rax 0, rip := d.rip + 5#64 } := by
    change step clearStatus d = _
    rw [clearStatus, step_mov_reg_imm .d .rax _ hd]
    simp [Value.writeView, Value.trunc]
  have stored : d = { c with mem := (s.mem.writeSize .q (s.regs.get .rbp)
      (if s.regs.get .rax = 0 then 1 else 0)), rip := s.rip + 14#64 } := by
    change step storeFlag c = _
    rw [storeFlag, step_mov_mem_reg .q (fromReg .rbp 0) .rax hc rfl]
    simp [Ea.addr, Ea.offset, fromReg, Cpu.getReg, same .rbp (by decide), mem, word, pos, BitVec.add_assoc]
  constructor <;>
    simp (config := {decide := true}) [last, stored, Regs.get_set_same, Regs.get_set_ne,
      same .rsp (by decide), hc, BitVec.add_assoc]

end Crypto.BlsKeyValidate.X86_64
