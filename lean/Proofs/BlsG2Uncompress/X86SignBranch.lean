import Proofs.BlsG2Uncompress.X86Layout
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def signMove : Instr := ⟨.mov .d (.reg .rax) (.reg .r12), 3⟩
def signShift : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 5), 4⟩
def signMask : Instr := ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩
def signPrepare : List Instr := [signMove, signShift, signMask]

def signCompare : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 384)), 8⟩
def signBranch : Instr := ⟨.jcc .e 14, 2⟩

theorem sign_code (adx : Bool) : ((code adx).drop 369).take 3 = signPrepare ∧
    instructionAt adx 0x594 = some signCompare ∧ instructionAt adx 0x59c = some signBranch := by cases adx <;> decide +kernel

structure SignPrepared (s t : Cpu) : Prop where
  bit : t.regs.get .rax = ((s.regs.get .r12 >>> (5 : Nat)) &&& 1#64)
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 10#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem prepare_sign (s : Cpu) (live : s.ms = none) : SignPrepared s (execute signPrepare s) := by
  let moved := step signMove s
  have moveDone := step_mov_reg_reg (s := s) (len := 3) .d .rax .r12 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms moveDone).trans live
  have movedRegs := congrArg Cpu.regs moveDone
  have movedMem := congrArg Cpu.mem moveDone
  have movedPC := congrArg Cpu.rip moveDone
  change moved.regs = s.regs.set .rax (Value.writeView .d (s.regs.get .rax) (s.getReg .d .r12)) at movedRegs
  change moved.mem = s.mem at movedMem
  change moved.rip = s.rip + 3#64 at movedPC
  let shifted := step signShift moved
  have shiftRegs : shifted.regs = moved.regs.set .rax
      (moved.regs.get .rax >>> (5 : Nat)) := by
    simp (config := {decide := true}) [shifted, signShift, step, Cpu.stopped, movedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView_q, Value.trunc_q, Flags.shiftCount]
  have shiftMem : shifted.mem = moved.mem := by
    simp (config := {decide := true}) [shifted, signShift, step, Cpu.stopped, movedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.shiftCount]
  have shiftPC : shifted.rip = moved.rip + 4#64 := by
    simp (config := {decide := true}) [shifted, signShift, step, Cpu.stopped, movedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.shiftCount]
  have shiftLive : shifted.ms = none := by
    simp (config := {decide := true}) [shifted, signShift, step, Cpu.stopped, movedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.shiftCount]
  have maskDone := step_and_reg_op (s := shifted) (len := 3) .d .rax false (.imm 1) shiftLive rfl
  change SignPrepared s (step signMask shifted)
  rw [show signMask = ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩ from rfl, maskDone]
  constructor <;>
    simp (config := {decide := true}) [Cpu.getReg, Cpu.readOperand, Value.writeView, Value.trunc, Size.mask,
      shiftRegs, shiftMem, shiftPC, movedRegs, movedMem, movedPC,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, shiftLive]
  bv_kernel

structure SignRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 384#64)
    then 24#64 else 10#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_sign (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 24#64) = true) :
    SignRouted s (execute [signCompare, signBranch] s) := by
  let mid := step signCompare s
  have facts : mid.rip = s.rip + 8#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.e.eval mid.flags = (s.regs.get .rax == s.mem.readSize .q (s.regs.get .rsp + 384#64)) := by
    simp [mid, signCompare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Cc.eval,
      Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc_q, fromReg,
      Ea.addr, Ea.offset]
    bv_omega
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + (2#64 + 14#64)) = true := by
    have same : mid.rip + (2#64 + 14#64) = s.rip + 24#64 := by rw [pos]; bv_omega
    rw [same]; exact target
  have branchTarget' : canonical (mid.rip + 16#64) = true := by simpa using branchTarget
  change SignRouted s (step signBranch mid)
  by_cases same : s.regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 384#64)
  · have transition : step signBranch mid = {mid with rip := mid.rip + (2#64 + 14#64)} := by
      simp [signBranch, step, Cpu.stopped, alive, flag, same, Cpu.setRipChecked, Op.lockIllegal, branchTarget', BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [same, pos, BitVec.add_assoc]
  · have transition : step signBranch mid = {mid with rip := mid.rip + 2#64} := by
      simp [signBranch, step, Cpu.stopped, alive, flag, same, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [same, pos, BitVec.add_assoc]


#print axioms sign_code
#print axioms prepare_sign
#print axioms route_sign

end Crypto.BlsG2Uncompress.X86_64
