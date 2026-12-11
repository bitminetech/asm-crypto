import Proofs.KzgFrAdd.X86Code
import Proofs.KzgFrAdd.Limbs
import Proofs.KzgFrSub.X86Serial

namespace Crypto.Kzg.FrAdd.X86_64

open X86 Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.Kzg.FrSub.X86_64 (limbsInRegisters)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (loadWord saveWord step_mov step_add_operand step_adc_operand adc_carry add_carry)
open Crypto.X86_64 (byteView_read64)

def clobbers : List GPR := [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11]

def savedSum (s : Cpu) : Words :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .r10, s.regs.get .r11⟩

def constantAddr (base : Val) : Val := base + BitVec.ofNat 64 x86ModulusOffset

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem sum_effect (s : Cpu) (live : s.ms = none) :
    let result := addLimbs (readLimbs s.mem (s.regs.get .rdi)) (readLimbs s.mem (s.regs.get .rsi))
    let out := execute sumCode s
    limbsInRegisters out = result.1 ∧ out.rip = s.rip + 30#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ clobbers, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [sumCode, loadInputs, loadWord, execute,
    step_mov, step_add_operand, step_adc_operand, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem,
    fromReg, Ea.addr, Ea.offset, Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne,
    Regs.get_set_same, byteView_read64, readLimbs, limbsInRegisters, addLimbs, adc_carry, add_carry, BitVec.add_assoc]
  intro r preserved
  simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨na, nc, _, _, n8, n9, _, _⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm n8, Ne.symm n9]

private theorem full_mask (w : Word) : w &&& Size.q.mask = w := by
  change w &&& 18446744073709551615#64 = w
  bv_kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem saved_effect (s : Cpu) (live : s.ms = none) :
    let out := execute saveSum s
    savedSum out = limbsInRegisters s ∧ limbsInRegisters out = limbsInRegisters s ∧
      out.rip = s.rip + 12#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ∉ clobbers, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [execute, saveSum, step_mov, live, Op.lockIllegal, Operand.locked,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip,
    Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same, full_mask,
    savedSum, limbsInRegisters, BitVec.add_assoc]
  intro r preserved
  simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨_, _, nd, ns, _, _, n10, n11⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm nd, Ne.symm ns, Ne.symm n10, Ne.symm n11]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem subtraction_effect (base : Val) (s : Cpu) (live : s.ms = none) (entry : s.rip = base + 42#64) :
    let difference := subLimbs (limbsInRegisters s) (readLimbs s.mem (constantAddr base))
    let out := execute subtractModulus s
    limbsInRegisters out = difference.1 ∧ out.flags.cf = difference.2 ∧ savedSum out = savedSum s ∧
      out.mem = s.mem ∧ out.ms = none ∧ ∀ r ∉ clobbers, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [subtractModulus, pool, execute,
    step_sub_operand, step_sbb_operand, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem, relative,
    Ea.addr, Ea.offset, Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne,
    Regs.get_set_same, byteView_read64, readLimbs, limbsInRegisters, subLimbs, sub_borrow, sbb_borrow, savedSum,
    constantAddr, x86ModulusOffset, entry, BitVec.add_assoc]
  intro r preserved
  simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨na, nc, _, _, n8, n9, _, _⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm n8, Ne.symm n9]

private theorem set_current_value (r : GPR) (regs : Regs) :
    regs.set r (regs.get r) = regs := by
  cases regs
  cases r <;> rfl

private theorem step_cmov_cf (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step ⟨.cmov .b .q dst (.reg src), 4⟩ s =
      (s.setReg .q dst (if s.flags.cf then s.regs.get src else s.regs.get dst)).setRip (s.rip + 4#64) := by
  cases h : s.flags.cf <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval, h, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Cpu.readOperand, Value.readHigh8, Value.writeView, Value.trunc, full_mask, set_current_value]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let out := execute selectResult s
    limbsInRegisters out = (if s.flags.cf then savedSum s else limbsInRegisters s) ∧
      out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ∉ clobbers, out.regs.get r = s.regs.get r := by
  cases h : s.flags.cf <;>
    simp (config := {decide := true}) [selectResult, execute, step_cmov_cf, live, h,
      Cpu.setReg, Cpu.getReg, Cpu.setRip, Value.writeView, Value.trunc, full_mask, set_current_value,
      Regs.get_set_ne, Regs.get_set_same, limbsInRegisters, savedSum]
  all_goals
    intro r preserved
    simp only [clobbers, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
    obtain ⟨na, nc, _, _, n8, n9, _, _⟩ := preserved
    simp [Regs.get_set_ne, Ne.symm na, Ne.symm nc, Ne.symm n8, Ne.symm n9]

open Crypto.P256.ModAdd.X86_64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X86_64 (byteView byteView_write64)

theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    byteView out.mem = writeLimbs (byteView s.mem) (s.regs.get .rdx) (limbsInRegisters s) ∧
      out.regs = s.regs ∧ out.ms = none := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    fromReg, BitVec.add_assoc, writeLimbs, writeWords, wordAt, limbsInRegisters, byteView_write64]

end Crypto.Kzg.FrAdd.X86_64
