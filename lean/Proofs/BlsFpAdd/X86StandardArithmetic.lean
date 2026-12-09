import Proofs.BlsFpAdd.X86StandardCode
import Proofs.BlsFpAdd.Limbs
import Proofs.BlsFpSub.X86Inputs
import Proofs.BlsFpNeg.X86Serial

namespace Crypto.BlsFpAdd.X86_64.Standard

open X86
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.BlsFpSub (addLimbs)
open Crypto.Curve25519Sub (subWord)
open Crypto.BlsFpNeg.X86_64 (memoryWords outputWords step_sub_operand step_sbb_operand sub_carry sbb_carry)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (step_add_operand step_adc_operand adc_carry add_carry step_mov saveWord)
open Crypto.X86_64 (byteView byteView_read64)

private theorem sbb_self (value : Word) (borrow : Bool) :
    (subWord value value borrow).1 = (if borrow then -1 else 0) := by
  cases borrow <;> simp [subWord]

private theorem zero_borrow (borrow : Bool) : (subWord (0#64) 0#64 borrow).2 = borrow := by
  cases borrow <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem additions_effect (s : Cpu) (live : s.ms = none) :
    let sum := addLimbs (outputWords s) (memoryWords s (s.regs.get .rdx))
    let out := execute additions s
    outputWords out = sum.1 ∧ out.regs.get .rsi = (if sum.2 then -1 else 0) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 26#64 := by
  simp (config := {decide := true}) [additions, execute, step_add_operand, step_adc_operand, step_sbb_operand,
    live, adc_carry, add_carry, sbb_self, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset,
    fromReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, outputWords, memoryWords, addLimbs]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem reduce_effect (s : Cpu) (live : s.ms = none) (carry : s.regs.get .rsi = 0#64) :
    let difference := subLimbs (outputWords s) (memoryWords s (s.rip + BitVec.ofNat 64 (x86ModulusOffset - 72)))
    let out := execute reduce s
    outputWords out = difference.1 ∧ out.flags.cf = difference.2 ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [reduce, execute, step_sub_operand, step_sbb_operand, live,
    carry, sub_carry, sbb_carry, zero_borrow, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset,
    modulusAt, relative, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same,
    Regs.get_set_ne, BitVec.add_assoc, outputWords, memoryWords, subLimbs, x86ModulusOffset, Crypto.BlsFpAdd.StandardImage.x86ModulusOffset]

private theorem full_mask (w : Word) : w &&& 0xffffffffffffffff#64 = w := by bv_kernel

private theorem set_current_value (r : GPR) (regs : Regs) : regs.set r (regs.get r) = regs := by
  cases regs
  cases r <;> rfl

private theorem step_cmov_cf (s : Cpu) (dst : GPR) (src : Operand) (len : Nat) (live : s.ms = none)
    (unlocked : src.locked = false) :
    step ⟨.cmov .b .q dst src, len⟩ s =
      (s.setReg .q dst (if s.flags.cf then s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
        else s.regs.get dst)).setRip (s.rip + BitVec.ofNat 64 len) := by
  cases h : s.flags.cf <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cc.eval, h, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Value.writeView, Value.trunc, X86.Size.mask, full_mask, set_current_value]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let out := execute select s
    outputWords out = (if s.flags.cf then memoryWords s (s.regs.get .rdi) else outputWords s) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none := by
  cases h : s.flags.cf <;>
    simp (config := {decide := true}) [select, execute, step_cmov_cf, live, h,
      Op.lockIllegal, Operand.locked, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem, fromReg, Ea.addr, Ea.offset,
      Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same,
      memoryWords, outputWords]

theorem stores_frame (s : Cpu) (live : s.ms = none) :
    let out := execute stores s
    out.regs = s.regs ∧ out.flags = s.flags ∧ out.ms = none ∧ out.rip = s.rip + 23#64 := by
  simp (config := {decide := true}) [stores, execute, saveWord, step_mov, live,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Ea.addr, Ea.offset,
    fromReg, BitVec.add_assoc]

end Crypto.BlsFpAdd.X86_64.Standard
