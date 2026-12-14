import Proofs.BlsFp2Sqrt.X86Children
import Proofs.BlsFpSqrt.X86Code

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86
open Crypto.ChaCha20.X86_64 (execute)

def compareLoad : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rcx }), 3⟩
def compareXor : Instr := ⟨.bin .xor .q (.reg .r8) (.mem { base := some .rdx }), 3⟩
def compareOr : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩
def advancePointer (r : GPR) : Instr := ⟨.bin .add .q (.reg r) (.imm 8#64), 4⟩
def decrement : Instr := ⟨.un .dec .d (.reg .r9), 3⟩
def repeatBranch : Instr := ⟨.jcc .ne (-22#64), 2⟩
def compareBody : List Instr := [compareLoad, compareXor, compareOr, advancePointer .rcx, advancePointer .rdx]
def comparePacket : List Instr := compareBody ++ [decrement, repeatBranch]

set_option maxRecDepth 16000 in
theorem compare_image :
    CodePacket 137 comparePacket ∧ CodePacket 395 comparePacket := by
  exact ⟨checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel), checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)⟩

theorem compare_load_effect (s : Cpu) (live : s.ms = none) :
    step compareLoad s = {s with
      regs := s.regs.set .r8 (s.mem.readSize .q (s.regs.get .rcx)), rip := s.rip + 3#64} := by
  simp [compareLoad, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView_q]

theorem compare_xor_effect (s : Cpu) (live : s.ms = none) :
    let word := s.regs.get .r8 ^^^ s.mem.readSize .q (s.regs.get .rdx)
    step compareXor s = {s with
      regs := s.regs.set .r8 word, rip := s.rip + 3#64,
      flags := Flags.logic .q word s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2} := by
  simp [compareXor, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Value.writeView_q, Value.trunc_q, Cpu.undefBit]

theorem compare_or_effect (s : Cpu) (live : s.ms = none) :
    let word := s.regs.get .rax ||| s.regs.get .r8
    step compareOr s = {s with
      regs := s.regs.set .rax word, rip := s.rip + 3#64,
      flags := Flags.logic .q word s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2} := by
  simp [compareOr, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Value.writeView_q, Value.trunc_q, Cpu.undefBit]

theorem compare_add_effect (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (advancePointer r) s = {s with
      regs := s.regs.set r (s.regs.get r + 8#64), rip := s.rip + 4#64,
      flags := Flags.add .q (s.regs.get r) 8#64 s.flags} := by
  simp [advancePointer, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Flags.addResult,
    Cpu.setFlags, Value.writeView_q, Value.trunc_q]

structure Compared (s t : Cpu) : Prop where
  lhs : t.regs.get .rcx = s.regs.get .rcx + 8#64
  rhs : t.regs.get .rdx = s.regs.get .rdx + 8#64
  counter : t.regs.get .r9 = s.regs.get .r9
  difference : t.regs.get .rax = s.regs.get .rax |||
    (s.mem.readSize .q (s.regs.get .rcx) ^^^ s.mem.readSize .q (s.regs.get .rdx))
  pc : t.rip = s.rip + 17#64
  memory : t.mem = s.mem
  live : t.ms = none
  still : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → r ≠ .r8 → t.regs.get r = s.regs.get r

set_option maxRecDepth 12000 in
theorem compare_body_effect (s : Cpu) (live : s.ms = none) : Compared s (execute compareBody s) := by
  simp only [compareBody, execute, List.foldl_cons, List.foldl_nil]
  rw [compare_load_effect _ live, compare_xor_effect _ (by exact live), compare_or_effect _ (by exact live),
    compare_add_effect _ .rcx (by exact live), compare_add_effect _ .rdx (by exact live)]
  constructor <;>
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]
  intro r a b c d
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm a), Regs.get_set_ne _ _ _ _ (Ne.symm b),
    Regs.get_set_ne _ _ _ _ (Ne.symm c), Regs.get_set_ne _ _ _ _ (Ne.symm d)]

end Crypto.BlsFp2Sqrt.X86_64
