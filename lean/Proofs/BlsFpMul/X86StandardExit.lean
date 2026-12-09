import Proofs.BlsFpMul.X86StandardLoop
import Proofs.BlsFpSub.WordBridge
import Proofs.ModularAdd.X86Subtract

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.P256.ModAdd (subWord)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)

def accumWords (s : Cpu) : Words := ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11, s.regs.get .r12, s.regs.get .r13⟩

def diffWords (s : Cpu) : Words := ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .rdx, s.regs.get .rsi, s.regs.get .rbx, s.regs.get .rbp⟩

def modulusAddress (base : Word) : Word := base + BitVec.ofNat 64 Standard.x86ModulusOffset

def modulusWords (s : Cpu) (base : Word) : Words :=
  let p := modulusAddress base
  ⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
    s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64), s.mem.readSize .q (p + 32#64), s.mem.readSize .q (p + 40#64)⟩

private theorem mov_eq_move (d r : GPR) : mov d r = move d r := rfl

private theorem zero_borrow (c : Bool) : (subWord 0#64 0#64 c).2 = c := by cases c <;> decide +kernel
private theorem zero_borrow_literal (c : Bool) : (subWord (0 : Word) (0 : Word) c).2 = c := zero_borrow c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem difference_effect (s : Cpu) (base : Word) (live : s.ms = none)
    (pc : s.rip = base + 2075#64) (upper : s.regs.get .r14 = 0#64) :
    let out := execute compareCode s
    let difference := subLimbs (accumWords s) (modulusWords s base)
    diffWords out = difference.1 ∧ out.flags.cf = difference.2 ∧
      accumWords out = accumWords s ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [compareCode, subPool, execute, move_effect, step_sub_operand, step_sbb_operand,
    sub_borrow, sbb_borrow, mov_eq_move, live, pc, upper, ripOperand, relative, Ea.addr, Ea.offset,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q,
    Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, accumWords, diffWords, modulusWords,
    modulusAddress, Standard.x86ModulusOffset, subLimbs, BitVec.add_assoc, zero_borrow, zero_borrow_literal]
  simp only [Crypto.BlsFpSub.subWord_agrees, true_and, and_true]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let after := execute selectCode s
    accumWords after = (if s.flags.cf then accumWords s else diffWords s) ∧
      after.mem = s.mem ∧ after.ms = none ∧ after.regs.get .rsp = s.regs.get .rsp := by
  cases carry : s.flags.cf <;>
    simp (config := {decide := true}) [selectCode, select, execute, accumWords, diffWords, X86.step, Cpu.stopped,
      live, Op.lockIllegal, Operand.locked, Cc.eval, carry, Cpu.readOperand, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Value.writeView_q, Value.trunc_q, Regs.get_set_same, Regs.get_set_ne]

end Crypto.BlsFpMul.X86_64.StandardCall
