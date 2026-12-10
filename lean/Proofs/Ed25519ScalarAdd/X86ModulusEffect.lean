import Proofs.Ed25519ScalarAdd.X86AddEffect
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def wordAt (words : Words) : Nat → Word
  | 0 => words.low
  | 1 => words.midLow
  | 2 => words.midHigh
  | _ => words.high

def writeLimbs (mem : Arm64.Memory) (base : Word) (words : Words) : Arm64.Memory :=
  writeWords mem base (wordAt words) 4

private theorem last_borrow (carry borrow : Bool) :
    (subWord (BitVec.ofNat 64 carry.toNat) 0#64 borrow).2 =
      decide (carry.toNat < borrow.toNat) := by
  cases carry <;> cases borrow <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem subtraction_effect (s : Cpu) (live : s.ms = none) (carry : Bool)
    (upper : s.regs.get .rax = BitVec.ofNat 64 carry.toNat) :
    let result := subLimbs (limbsInRegisters s) (readLimbs s.mem (s.regs.get .rdx))
    let out := execute subtractModulus s
    limbsInRegisters out = result.1 ∧ out.flags.cf = decide (carry.toNat < result.2.toNat) ∧
      out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  simp (config := {decide := true}) [
    subtractModulus, execute, step_sub_operand, step_sbb_operand, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.setRip, Cpu.readMem, atReg, fromReg, Ea.addr, Ea.offset,
    Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same, byteView_read64,
    readLimbs, limbsInRegisters, subLimbs, upper, last_borrow, sub_borrow, sbb_borrow]
  intro r preserved
  simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
  obtain ⟨na, n8, n9, n10, n11⟩ := preserved
  simp [Regs.get_set_ne, Ne.symm na, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

private theorem full_mask (word : Word) : word &&& 18446744073709551615#64 = word := by bv_kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem stores_effect (s : Cpu) (live : s.ms = none) :
    let out := execute saveResult s
    byteView out.mem = writeLimbs (byteView s.mem) (s.regs.get .rcx) (limbsInRegisters s) ∧
      out.regs = s.regs ∧ out.flags = s.flags ∧ out.ms = none := by
  simp (config := {decide := true}) [saveResult, execute, step_mov, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
    Cpu.setRip, Cpu.writeMem, atReg, fromReg, Ea.addr, Ea.offset, Value.readHigh8, Value.trunc,
    Value.writeView, X86.Size.mask, full_mask, byteView_write64, writeLimbs, writeWords, wordAt, limbsInRegisters]

private theorem set_current_value (r : GPR) (regs : Regs) :
    regs.set r (regs.get r) = regs := by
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
set_option maxHeartbeats 6000000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let out := execute selectResult s
    limbsInRegisters out =
        (if s.flags.cf then readLimbs s.mem (s.regs.get .rcx) else limbsInRegisters s) ∧
      out.mem = s.mem ∧ out.ms = none ∧
      ∀ r ∉ coreClobbered, out.regs.get r = s.regs.get r := by
  cases h : s.flags.cf <;>
    simp (config := {decide := true}) [
      selectResult, execute, step_cmov_cf, live, h, Op.lockIllegal, Operand.locked,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.getReg, Cpu.setRip, Cpu.readMem, atReg, fromReg, Ea.addr, Ea.offset,
      Value.readHigh8, Value.trunc, Value.writeView, Regs.get_set_ne, Regs.get_set_same,
      byteView_read64, readLimbs, limbsInRegisters]
  all_goals
    intro r preserved
    simp only [coreClobbered, List.mem_cons, List.not_mem_nil, or_false, not_or] at preserved
    obtain ⟨_, n8, n9, n10, n11⟩ := preserved
    simp [Regs.get_set_ne, Ne.symm n8, Ne.symm n9, Ne.symm n10, Ne.symm n11]

end Crypto.Ed25519.ScalarAdd.X86_64
