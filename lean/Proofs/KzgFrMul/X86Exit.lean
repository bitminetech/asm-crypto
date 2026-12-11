import Proofs.KzgFrMul.X86SignedLow
import Proofs.KzgFrMul.Reduction
import Proofs.ModularAdd.X86Subtract

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)

def exitSubtract : List Instr :=
  [move .rax .r8, ⟨.bin .sub .q (.reg .rax) (ripOperand 947 10 0), 7⟩,
   move .rcx .r9, ⟨.bin .sbb .q (.reg .rcx) (ripOperand 947 20 8), 7⟩,
   move .rdx .r10, ⟨.bin .sbb .q (.reg .rdx) (ripOperand 947 30 16), 7⟩,
   move .rdi .r11, ⟨.bin .sbb .q (.reg .rdi) (ripOperand 947 40 24), 7⟩,
   ⟨.bin .sbb .q (.reg .r12) (.imm 0), 4⟩]

def choose (d r : GPR) : Instr := ⟨.cmov .ae .q d (.reg r), 4⟩

def exitSelect : List Instr := [choose .r8 .rax, choose .r9 .rcx, choose .r10 .rdx, choose .r11 .rdi]

set_option maxRecDepth 8192 in
theorem exact_reduction : ((x86Instructions.drop 264).take 13).mapM decodeChunk =
    some (exitSubtract ++ exitSelect) := by decide +kernel

def accumWords (s : Cpu) : Words := ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

def diffWords (s : Cpu) : Words := ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .rdx, s.regs.get .rdi⟩

def modulusAddress (base : Word) : Word := base + BitVec.ofNat 64 x86ModulusOffset

def modulusWords (s : Cpu) (base : Word) : Words :=
  let p := modulusAddress base
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
    s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64)⟩

private theorem zero_borrow (c : Bool) : (subWord 0#64 0#64 c).2 = c := by cases c <;> decide +kernel
private theorem zero_borrow_literal (c : Bool) : (subWord (0 : Word) (0 : Word) c).2 = c := zero_borrow c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem difference_effect (s : Cpu) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + 947#64) (upper : s.regs.get .r12 = 0#64) :
    let out := execute exitSubtract s
    let difference := subLimbs (accumWords s) (modulusWords s base)
    diffWords out = difference.1 ∧ out.flags.cf = difference.2 ∧
      accumWords out = accumWords s ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15 ∧ out.regs.get .rsi = s.regs.get .rsi := by
  simp (config := {decide := true}) [exitSubtract, execute, move_effect, step_sub_operand, step_sbb_operand,
    sub_borrow, sbb_borrow, live, pc, upper, ripOperand, relative, Ea.addr, Ea.offset,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q,
    Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, accumWords, diffWords, modulusWords,
    modulusAddress, x86ModulusOffset, subLimbs, BitVec.add_assoc, zero_borrow, zero_borrow_literal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let after := execute exitSelect s
    accumWords after = (if s.flags.cf then accumWords s else diffWords s) ∧
      after.mem = s.mem ∧ after.ms = none ∧ after.regs.get .rsp = s.regs.get .rsp ∧
      after.regs.get .r14 = s.regs.get .r14 ∧ after.regs.get .r15 = s.regs.get .r15 ∧ after.regs.get .rsi = s.regs.get .rsi := by
  cases carry : s.flags.cf <;>
    simp (config := {decide := true}) [exitSelect, choose, execute, accumWords, diffWords, X86.step, Cpu.stopped,
      live, Op.lockIllegal, Operand.locked, Cc.eval, carry, Cpu.readOperand, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Value.writeView_q, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne]

end Crypto.Kzg.FrMul.X86_64
