import Proofs.BlsFpSub.X86StandardCode
import Proofs.BlsFpSub.X86Inputs
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsFpSub.X86_64.Standard

open Crypto.BlsFpSub.X86_64 (borrowMask)
open X86
open Crypto.X25519.Add (Word)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305 (addWord)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand add_carry adc_carry save_word_effect)

private theorem save_carry (a : Word) (carry : Bool) :
    Flags.sbbResult .q a a carry = borrowMask carry := by
  cases carry <;> simp [Flags.sbbResult, Flags.carryVal, borrowMask]

private theorem q_mask (w : Word) : w &&& Size.q.mask = w := by
  change w &&& 18446744073709551615#64 = w
  bv_kernel

private theorem restored_carry (carry : Bool) :
    (!Value.isZero .q (borrowMask carry)) = carry := by
  cases carry <;> decide +kernel

def modulusAddress (base : Word) : Word := base + BitVec.ofNat 64 x86ModulusOffset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem first_effect (s : Cpu) (live : s.ms = none) (base : Val) (pc : s.rip = base + 49#64) :
    let p := s.mem.readSize .q (modulusAddress base) &&& s.regs.get .rsi
    let result := addWord (s.regs.get .rax) p false
    let out := execute firstLimb s
    out.mem = s.mem.writeSize .q (s.regs.get .rdi) result.1 ∧
      out.flags.cf = result.2 ∧ out.ms = none ∧ out.rip = s.rip + 16#64 ∧
      ∀ r ∉ ([.rax, .rdx] : List GPR), out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [firstLimb, maskLimb, execute, step_mov, step_and_reg_op, step_add_operand,
    add_carry, save_word_effect, Live, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Cpu.getReg,
    relative, Ea.addr, Ea.offset, fromReg, Value.readHigh8, Value.writeView, Value.trunc,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, q_mask, modulusAddress, x86ModulusOffset, pc]
  all_goals
    intro r na nd
    simp [Regs.get_set_ne, Ne.symm na, Ne.symm nd]

def tailRegisters : List GPR := [.rcx, .r8, .r9, .r10, .r11]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem carry_effect (s : Cpu) (live : s.ms = none) (r : GPR) (selected : r ∈ tailRegisters)
    (offset after : Nat) :
    let load := s.rip + 10#64 + BitVec.ofNat 64 (x86ModulusOffset + offset - after)
    let p := s.mem.readSize .q load &&& s.regs.get .rsi
    let result := addWord (s.regs.get r) p s.flags.cf
    let out := execute (carryLimb r offset after) s
    out.mem = s.mem.writeSize .q (s.regs.get .rdi + BitVec.ofNat 64 offset) result.1 ∧
      out.flags.cf = result.2 ∧ out.ms = none ∧ out.rip = s.rip + 23#64 ∧
      ∀ kept ∉ ([.rax, .rdx, r] : List GPR), out.regs.get kept = s.regs.get kept := by
  cases r <;> simp only [tailRegisters, List.mem_cons, List.not_mem_nil, GPR.noConfusion, or_false] at selected
  all_goals try contradiction
  all_goals
    simp (config := {decide := true}) [carryLimb, maskLimb, execute, step_mov, step_and_reg_op, step_sbb_reg_op,
      step_neg_reg, step_adc_operand, adc_carry, save_word_effect, Live, live, Op.lockIllegal, Operand.locked,
      Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Cpu.getReg, relative, Ea.addr, Ea.offset, fromReg,
      Value.readHigh8, Value.writeView, Value.trunc, Regs.get_set_same, Regs.get_set_ne,
      BitVec.add_assoc, Flags.neg, Flags.fromResult, save_carry, q_mask, restored_carry]
  all_goals
    try simp only [restored_carry, true_and]
    intro q na nd nr
    simp [Regs.get_set_ne, Ne.symm na, Ne.symm nd, Ne.symm nr]

end Crypto.BlsFpSub.X86_64.Standard
