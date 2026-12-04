import Proofs.P256ModMul.X86Program

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.X86_64 (mulOperand step_multiply)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305 (Word mulWords addWord)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand add_carry adc_carry)
open Crypto.Kzg.FrMul (multiplyAccumulate)

private theorem register_multiply (s : Cpu) (digit : GPR) (live : s.ms = none) :
    X86.step (multiplyDigit digit) s =
      let a := s.regs.get .rax
      let b := s.regs.get digit
      let (p, h) := mulWords a b
      let (sf, t) := s.undefBit
      let (zf, t) := t.undefBit
      let (af, t) := t.undefBit
      let (pf, t) := t.undefBit
      ((t.setFlags (Flags.mulFlags (Value.mulOverflow .q a b) sf zf af pf s.flags)).setMdPair
        .q p h).setRip (s.rip + 3#64) := by
  simpa only [multiplyDigit, mulOperand, Cpu.readOperand, Cpu.getReg, Value.trunc_q] using
    step_multiply s (.reg digit) 3 live (by rfl)

private theorem addWord_comm (a b : Word) (carry : Bool) : addWord a b carry = addWord b a carry := by
  simp [addWord, Nat.add_comm]

private theorem addWord_zero (a : Word) : addWord a 0#64 false = (a, false) := by
  have bound : a.toNat < Crypto.Poly1305.radix := a.isLt
  simp [addWord, Nat.not_le_of_gt bound]

private theorem zero_addWord (a : Word) : addWord 0#64 a false = (a, false) :=
  (addWord_comm 0#64 a false).trans (addWord_zero a)

def writesLimb (dst : GPR) : List GPR := [.rax, .rdx, .rbp, dst]

def writesLast : List GPR := [.rax, .rdx, .r11, .r12, .r13]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem first_limb_effect (s : Cpu) (digit : GPR) (live : s.ms = none) :
    let out := execute (firstLimb digit) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get digit) 0 (s.regs.get .r8)
    out.regs.get .r8 = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 13#64 ∧
      ∀ r ∉ writesLimb .r8, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [firstLimb, execute, register_multiply, add, adc, Crypto.Poly1305.X86_64.move,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, addWord_zero, zero_addWord,
    add_carry, adc_carry, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg,
    Cpu.setRip, Cpu.setMdPair, Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped,
    Operand.isMem, wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne,
    addWord_comm, BitVec.add_assoc, writesLimb]
  intro r na nd np nr
  simp [Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd, Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem middle_limb_effect (s : Cpu) (digit acc : GPR) (live : s.ms = none)
    (known : acc ∈ ([.r9, .r10] : List GPR)) :
    let out := execute (middleLimb digit acc) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get digit) (s.regs.get .rbp) (s.regs.get acc)
    out.regs.get acc = answer.1 ∧ out.regs.get .rbp = answer.2 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 20#64 ∧
      ∀ r ∉ writesLimb acc, out.regs.get r = s.regs.get r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl <;>
    simp (config := {decide := true}) [middleLimb, execute, register_multiply, add, adc, Crypto.Poly1305.X86_64.move,
      step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
      Cpu.setMdPair, Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem,
      wellFormed2, Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm,
      BitVec.add_assoc, writesLimb]
  all_goals intro r na nd np nr
  all_goals simp [Regs.get_set_ne, na, nd, np, nr, Ne.symm na, Ne.symm nd, Ne.symm np, Ne.symm nr]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
theorem last_limb_effect (s : Cpu) (digit : GPR) (live : s.ms = none) :
    let out := execute (lastLimb digit) s
    let answer := multiplyAccumulate (s.regs.get .rax) (s.regs.get digit) (s.regs.get .rbp) (s.regs.get .r11)
    let carry := addWord (s.regs.get .r12) answer.2 false
    out.regs.get .r11 = answer.1 ∧ out.regs.get .r12 = carry.1 ∧
      out.regs.get .r13 = (addWord (s.regs.get .r13) 0 carry.2).1 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 24#64 ∧
      ∀ r ∉ writesLast, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [lastLimb, execute, register_multiply, add, adc,
    step_add_operand, step_adc_operand, step_mov, live, multiplyAccumulate, add_carry, adc_carry,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.setMdPair,
    Cpu.undefBit, Op.lockIllegal, Operand.locked, Cpu.stopped, Operand.isMem, wellFormed2,
    Value.writeView, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne, addWord_comm, BitVec.add_assoc,
    writesLast]
  intro r na nd n11 n12 n13
  simp [Regs.get_set_ne, na, nd, n11, n12, n13, Ne.symm na, Ne.symm nd, Ne.symm n11,
    Ne.symm n12, Ne.symm n13]

end Crypto.P256.ModMul.X86_64
