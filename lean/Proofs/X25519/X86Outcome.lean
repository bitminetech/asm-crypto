import Proofs.X25519.LinkedLayout
import Proofs.X25519.Specification
import Proofs.X25519Add.X86Serial

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X25519.Add.X86_64 (resultWords storeWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.X86_64 (byteView byteView_write64)

def orIntoProbe (source : GPR) : Instr := ⟨.bin .or .q (.reg .rax) (.reg source), 3⟩

def statusImm (n : Val) : Instr := ⟨.mov .d (.reg .rax) (.imm n), 5⟩

def computeProbe : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg .r8), 3⟩, orIntoProbe .r9, orIntoProbe .r10,
   orIntoProbe .r11, statusImm 7]

def skipOutput : Instr := ⟨.jcc .e 21, 2⟩

def store (source : GPR) (offset : Val) : Instr :=
  ⟨.mov .q (.mem { base := some .rbp, disp := offset }) (.reg source), 4⟩

def commitOutput : List Instr :=
  [store .r8 0, store .r9 8, store .r10 16, store .r11 24, statusImm 0]

set_option maxRecDepth 16384 in
theorem output_bytes :
    ((instructions.drop 188).take 11).mapM decodeChunk =
      some (computeProbe ++ [skipOutput] ++ commitOutput) := by
  decide +kernel

private theorem fullMask (value : Val) : value &&& 0xffffffffffffffff#64 = value := by
  exact BitVec.and_allOnes

private theorem step_statusImm (s : Cpu) (live : s.ms = none) (value : Val) :
    step (statusImm value) s =
      (s.setReg .q .rax (value &&& 0xffffffff#64)).setRip (s.rip + 5#64) := by
  simp [statusImm, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView, Size.mask, BitVec.and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem computeProbe_effect (s : Cpu) (live : s.ms = none) :
    let out := execute computeProbe s
    out.flags.zf = decide (zeroProbe (resultWords s) = 0#64) ∧
      out.regs.get .rax = 7 ∧ out.regs.get .rbp = s.regs.get .rbp ∧
      resultWords out = resultWords s ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 17 := by
  simp (config := {decide := true}) [computeProbe, orIntoProbe, execute, step_mov, step_statusImm,
    step_or_reg_op, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Value.writeView, Value.isZero, Value.trunc, Size.mask, Flags.logic, Flags.fromResult, fullMask,
    Regs.get_set_same, Regs.get_set_ne, resultWords, zeroProbe, BitVec.or_assoc, BitVec.add_assoc]
  apply Bool.eq_iff_iff.mpr
  simp

theorem skipOutput_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 23#64) = true) :
    step skipOutput s = s.setRip (if s.flags.zf then s.rip + 23 else s.rip + 2) := by
  cases h : s.flags.zf <;> simp [skipOutput, step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, h,
    BitVec.add_assoc, Cpu.setRip, Cpu.setRipChecked, target]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem commitOutput_effect (s : Cpu) (live : s.ms = none) :
    let out := execute commitOutput s
    byteView out.mem = storeWords (byteView s.mem) (s.regs.get .rbp) (resultWords s) ∧
      out.regs.get .rax = 0 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧
      out.rip = s.rip + 21 := by
  simp (config := {decide := true}) [commitOutput, store, execute, step_mov, step_statusImm, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, BitVec.add_assoc, storeWords, resultWords, fullMask,
    byteView_write64, Value.writeView, Value.trunc, Size.mask, Regs.get_set_same, Regs.get_set_ne]

def finishOutput (s : Cpu) : Cpu :=
  let before := execute computeProbe s
  let after := step skipOutput before
  if before.flags.zf then after else execute commitOutput after

attribute [local irreducible] execute

theorem finishOutput_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 40#64) = true) :
    let out := finishOutput s
    byteView out.mem = (if zeroProbe (resultWords s) = 0#64 then byteView s.mem else
      storeWords (byteView s.mem) (s.regs.get .rbp) (resultWords s)) ∧
    out.regs.get .rax = (if zeroProbe (resultWords s) = 0#64 then 7 else 0) ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧ out.rip = s.rip + 40 := by
  let tested := execute computeProbe s
  let next := step skipOutput tested
  obtain ⟨probe, status, dst, words, sp, memory, testedLive, testedPC⟩ := computeProbe_effect s live
  have branchTarget : canonical (tested.rip + 23#64) = true := by
    change canonical ((execute computeProbe s).rip + 23#64) = true
    rw [testedPC, BitVec.add_assoc]
    exact target
  have path := skipOutput_effect tested testedLive branchTarget
  have selected : finishOutput s = if tested.flags.zf then next else execute commitOutput next := rfl
  change byteView (finishOutput s).mem = _ ∧ _
  rw [selected]
  by_cases zero : zeroProbe (resultWords s) = 0#64
  · have testedZ : tested.flags.zf = true := probe.trans (decide_eq_true zero)
    have go : next = tested.setRip (tested.rip + 23) := by dsimp only [next]; rw [path, if_pos testedZ]
    simp only [testedZ, if_true, if_pos zero, go]
    refine ⟨congrArg byteView memory, status, sp, testedLive, ?_⟩
    change tested.rip + 23 = s.rip + 40
    rw [show tested.rip = s.rip + 17 from testedPC, BitVec.add_assoc]
    rfl
  · have testedNZ : tested.flags.zf = false := probe.trans (decide_eq_false zero)
    have go : next = tested.setRip (tested.rip + 2) := by dsimp only [next]; rw [path, if_neg (by simp [testedNZ])]
    have nextLive : next.ms = none := by rw [go]; exact testedLive
    obtain ⟨stored, success, keptSP, running, pc⟩ := commitOutput_effect next nextLive
    simp only [testedNZ, Bool.false_eq_true, if_false, if_neg zero]
    refine ⟨?_, success, keptSP.trans ?_, running, ?_⟩
    · rw [stored, go]
      change storeWords (byteView tested.mem) (tested.regs.get .rbp) (resultWords tested) = _
      rw [show tested.mem = s.mem from memory, show tested.regs.get .rbp = s.regs.get .rbp from dst,
        show resultWords tested = resultWords s from words]
    · rw [go]
      exact sp
    · rw [pc, go]
      change tested.rip + 2 + 21 = s.rip + 40
      rw [show tested.rip = s.rip + 17 from testedPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl

end Crypto.X25519.Ladder.X86_64
