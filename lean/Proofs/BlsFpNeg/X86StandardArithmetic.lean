import Proofs.BlsFpNeg.X86StandardCode
import Proofs.BlsFpNeg.Limbs

namespace Crypto.BlsFpNeg.X86_64.Standard

open X86 Crypto.BlsFpNeg
open Crypto.X25519.Add (Word)
open Crypto.Curve25519Sub (subWord)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect saveWord step_mov step_and)

def memoryWords (s : Cpu) (address : Val) : Words :=
  ⟨s.mem.readSize .q address, s.mem.readSize .q (address + 8),
    s.mem.readSize .q (address + 16), s.mem.readSize .q (address + 24),
    s.mem.readSize .q (address + 32), s.mem.readSize .q (address + 40)⟩

def outputWords (s : Cpu) : Words :=
  ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .r8, s.regs.get .r9,
    s.regs.get .r10, s.regs.get .r11⟩

private theorem fullMask (w : Word) : w &&& 0xffffffffffffffff#64 = w := by bv_kernel

private theorem neg_sbb_mask (a old : Word) :
    Flags.sbbResult .q old old (!Value.isZero .q a) = (if a = 0 then 0 else -1) := by
  simp only [Flags.sbbResult, Flags.carryVal, Value.isZero, Value.trunc, Size.mask]
  by_cases zero : a = 0#64 <;> simp [zero, fullMask]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12500000 in
theorem testZero_effect (s : Cpu) (live : s.ms = none) :
    let out := execute testZero s
    out.regs.get .rdx = nonzeroMask (memoryWords s (s.regs.get .rsi)) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsi = s.regs.get .rsi ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 29 := by
  simp (config := {decide := true}) [testZero, execute, load_word_effect, orWord, step_or_reg_op,
    step_neg_reg, step_sbb_reg_op, Live, live, Operand.locked, Flags.neg, Flags.fromResult,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
    Value.writeView, Value.trunc, Size.mask, fullMask, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, memoryWords, nonzeroMask, Words.orReduce, neg_sbb_mask]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem loadConstants_effect (s : Cpu) (live : s.ms = none) :
    let out := execute loadConstants s
    outputWords out = memoryWords s (s.rip + BitVec.ofNat 64 (x86ModulusOffset - 29)) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsi = s.regs.get .rsi ∧
      out.regs.get .rdx = s.regs.get .rdx ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [loadConstants, copyConstant, execute, step_mov, live,
    wellFormed2, Operand.isMem, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc,
    outputWords, memoryWords, x86ModulusOffset, Crypto.BlsFpNeg.StandardImage.x86ModulusOffset]

private theorem sub_word_no_borrow (a b : Word) : (subWord a b false).1 = a - b := by
  simp [subWord]

private theorem sbb_word (a b : Word) (borrow : Bool) :
    Flags.sbbResult .q a b borrow = (subWord a b borrow).1 := by
  cases borrow <;> simp [Flags.sbbResult, Flags.carryVal, subWord]

theorem sbb_carry (a b : Word) (borrow : Bool) (flags : Flags) :
    (Flags.sbb .q a b borrow flags).cf = (subWord a b borrow).2 := by
  cases borrow <;> simp [Flags.sbb, Flags.sbbCF, Value.uval, subWord]

theorem sub_carry (a b : Word) (flags : Flags) :
    (Flags.sub .q a b flags).cf = (subWord a b false).2 := by
  simp [Flags.sub, Flags.subCF, Value.uval, subWord]

theorem step_sub_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat)
    (live : s.ms = none) (unlocked : (Op.bin .sub .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .sub .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.sub .q a b s.flags)).setReg .q dst (subWord a b false).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Flags.subResult, sub_word_no_borrow]

theorem step_sbb_operand (s : Cpu) (dst : GPR) (src : Operand) (len : Nat)
    (live : s.ms = none) (unlocked : (Op.bin .sbb .q (.reg dst) src).lockIllegal = false) :
    step ⟨.bin .sbb .q (.reg dst) src, len⟩ s =
      let a := s.regs.get dst
      let b := s.readOperand .q (s.rip + BitVec.ofNat 64 len) src
      ((s.setFlags (Flags.sbb .q a b s.flags.cf s.flags)).setReg .q dst (subWord a b s.flags.cf).1).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  have shape : wellFormed2 (.reg dst) src = true := rfl
  rw [step]
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, unlocked, shape, Bool.not_true]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, sbb_word]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let out := execute difference s
    outputWords out = (subLimbs (outputWords s) (memoryWords s (s.regs.get .rsi))).1 ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rdx = s.regs.get .rdx ∧
      out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [difference, execute, step_sub_operand, step_sbb_operand, live,
    sub_carry, sbb_carry, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, fromReg,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, outputWords, memoryWords, subLimbs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem mask_effect (s : Cpu) (live : s.ms = none) :
    let out := execute mask s
    outputWords out = (outputWords s).mask (s.regs.get .rdx) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [mask, execute, step_and, live, Cpu.undefBit,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    outputWords, Words.mask]

end Crypto.BlsFpNeg.X86_64.Standard
