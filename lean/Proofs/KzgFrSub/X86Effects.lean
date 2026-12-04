import Proofs.KzgFrSub.X86Code
import Proofs.ModularSub.LimbArithmetic
import Proofs.ModularAdd.X86Serial

namespace Crypto.Kzg.FrSub.X86_64

open X86 Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs step_sub_operand step_sbb_operand)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (loadWord step_mov step_add_operand step_adc_operand adc_carry add_carry)
open Crypto.X86_64 (byteView_read64)

def limbsInRegisters (s : Cpu) : Words :=
  ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .r8, s.regs.get .r9⟩

def maskedInRegisters (s : Cpu) : Words :=
  ⟨s.regs.get .rsi, s.regs.get .r10, s.regs.get .r11, s.regs.get .rdx⟩

def coreClobbered : List GPR := [.rdx, .rax, .rcx, .r8, .r9]

private def borrowMask (borrow : Bool) : Word := if borrow then 18446744073709551615#64 else 0#64

private theorem and_q_mask (word : Word) : word &&& Size.q.mask = word := by
  change word &&& 18446744073709551615#64 = word
  bv_kernel

private theorem subtract_self (word : Word) (borrow : Bool) : (subWord word word borrow).1 = borrowMask borrow := by
  have value := subWord_value word word borrow
  have bound := (subWord word word borrow).1.isLt
  apply BitVec.eq_of_toNat_eq
  cases borrow
  · cases carry : (subWord word word false).2 <;>
      simp [borrowMask, carry, B] at value bound ⊢ <;> omega
  · cases carry : (subWord word word true).2 <;>
      simp [borrowMask, carry, B] at value bound ⊢ <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let result := subLimbs (readLimbs s.mem (s.regs.get .rsi)) (readLimbs s.mem (s.regs.get .rdx))
    let out := execute difference s
    limbsInRegisters out = result.1 ∧ out.regs.get .rdx = borrowMask result.2 ∧
      out.rip = s.rip + 33#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [difference, loadInputs, loadWord, execute,
    step_mov, step_sub_operand, step_sbb_operand, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem,
    fromReg, Ea.addr, Ea.offset, Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne,
    Regs.get_set_same, byteView_read64, readLimbs, limbsInRegisters, subLimbs, and_q_mask, subtract_self,
    Crypto.P256.ModAdd.X86_64.sub_borrow, Crypto.P256.ModAdd.X86_64.sbb_borrow, BitVec.add_assoc]
  intro r preserved
  simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨nd, na, nc, n8, n9⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm nd, Ne.symm na, Ne.symm nc, Ne.symm n8, Ne.symm n9]


def constantAddr (base : Val) : Val := base + BitVec.ofNat 64 x86ModulusOffset

def maskedWords (w : Words) (borrow : Bool) : Words :=
  if borrow then w else ⟨0, 0, 0, 0⟩

private theorem full_mask (w : Word) : w &&& 18446744073709551615#64 = w := by bv_kernel

private theorem full_mask_left (w : Word) : 18446744073709551615#64 &&& w = w := by
  rw [BitVec.and_comm]
  exact full_mask w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem constants_effect (base : Val) (s : Cpu) (live : s.ms = none)
    (entry : s.rip = base + 33#64) (borrow : Bool) (mask : s.regs.get .rdx = borrowMask borrow) :
    let out := execute constants s
    maskedInRegisters out = maskedWords (readLimbs s.mem (constantAddr base)) borrow ∧
      limbsInRegisters out = limbsInRegisters s ∧ out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ∉ ([.rsi, .r10, .r11, .rdx] : List GPR), out.regs.get r = s.regs.get r := by
  cases borrow <;>
    simp (config := {decide := true}) [constants, execute, step_mov, step_and_reg_op, Live, Cpu.stopped, live,
      Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
      Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc, Value.writeView,
      Regs.get_set_ne, Regs.get_set_same, relative, Ea.addr, Ea.offset, entry, BitVec.add_assoc,
      and_q_mask, mask, borrowMask, full_mask, full_mask_left, maskedInRegisters, limbsInRegisters, constantAddr, x86ModulusOffset,
      readLimbs, maskedWords, byteView_read64]
  all_goals
    intro r ns n10 n11 nd
    simp [Regs.get_set_ne, Ne.symm ns, Ne.symm n10, Ne.symm n11, Ne.symm nd]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem correction_effect (s : Cpu) (live : s.ms = none) :
    let out := execute correction s
    limbsInRegisters out = (addLimbs (limbsInRegisters s) (maskedInRegisters s)).1 ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [correction, execute, step_add_operand, step_adc_operand, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip,
    Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same, and_q_mask, limbsInRegisters, maskedInRegisters,
    addLimbs, adc_carry, add_carry]
  intro r kept
  simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at kept
  obtain ⟨_, na, nc, n8, n9⟩ := kept
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm n8, Ne.symm n9]

end Crypto.Kzg.FrSub.X86_64
