import Proofs.BlsFpSub.X86Code
import Proofs.BlsFpSub.Limbs
import Proofs.BlsFpNeg.X86Arithmetic

namespace Crypto.BlsFpSub.X86_64

open X86
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (subLimbs)
open Crypto.BlsFpNeg.X86_64 (outputWords memoryWords step_sub_operand step_sbb_operand sub_carry sbb_carry)
open Crypto.Curve25519Sub (subWord)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def borrowMask (borrow : Bool) : Word := if borrow then -1 else 0

private theorem sbb_self (value : Word) (borrow : Bool) :
    (subWord value value borrow).1 = borrowMask borrow := by
  cases borrow <;> simp [subWord, borrowMask]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem inputs_effect (s : Cpu) (live : s.ms = none) :
    let out := execute inputs s
    outputWords out = memoryWords s (s.regs.get .rsi) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 23#64 ∧
      out.regs.get .rdx = s.regs.get .rdx ∧
      ∀ r ∉ ([.rax, .rcx, .r8, .r9, .r10, .r11] : List GPR), out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [inputs, execute, load_word_effect, live, outputWords, memoryWords,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  intro r na nc n8 n9 n10 n11
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let diff := subLimbs (outputWords s) (memoryWords s (s.regs.get .rdx))
    let out := execute differences s
    outputWords out = diff.1 ∧ out.regs.get .rsi = borrowMask diff.2 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 26#64 ∧
      ∀ r ∉ ([.rax, .rcx, .rsi, .r8, .r9, .r10, .r11] : List GPR), out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [differences, execute, step_sub_operand, step_sbb_operand, live,
    sub_carry, sbb_carry, sbb_self, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset,
    fromReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, outputWords, memoryWords, subLimbs]
  intro r na nc ns n8 n9 n10 n11
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm ns, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

end Crypto.BlsFpSub.X86_64
