import Proofs.P256ModMul.X86Round
import Proofs.P256ModMul.ReduceWide
import Proofs.ModularAdd.X86Subtract

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow borrow_order)
open Crypto.Kzg.FrMul (pack)
open Crypto.Kzg.FrMul.X86_64 (inputWord limbWords)

def accumLimbs (s : Cpu) : Words := ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

def diffLimbs (s : Cpu) : Words := ⟨s.regs.get .rax, s.regs.get .rdx, s.regs.get .r14, s.regs.get .r15⟩

def modulusLimbs (s : Cpu) : Words :=
  ⟨inputWord s .rcx 0, inputWord s .rcx 8, inputWord s .rcx 16, inputWord s .rcx 24⟩

theorem accumulator_wide (s : Cpu) : wideValue (accumLimbs s) (s.regs.get .r12) = pack (limbWords s) := by
  unfold wideValue accumLimbs Words.value limbWords
  simp only [List.map_cons, List.map_nil, pack, Nat.mul_zero, Nat.add_zero, radix]
  ring

theorem modulus_packed (s : Cpu) : (modulusLimbs s).value = pack (modulusWords s) := by
  unfold modulusLimbs modulusWords Words.value
  simp only [pack, Nat.mul_zero, Nat.add_zero]
  ring

private theorem upper_borrow (high : Word) (borrow : Bool) :
    (subWord high 0 borrow).2 = (high == 0 && borrow) := by
  rw [borrow_order]
  cases borrow with
  | false => simp
  | true =>
    simp only [Bool.toNat_true, Bool.and_true]
    by_cases zero : high = 0
    · subst high
      decide
    · have nonzero : high.toNat ≠ 0 := by
        intro h
        exact zero (BitVec.eq_of_toNat_eq h)
      rw [beq_eq_false_iff_ne.mpr zero]
      exact decide_eq_false (by change ¬high.toNat < 0 + 1; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let out := execute subtract s
    let difference := subLimbs (accumLimbs s) (modulusLimbs s)
    diffLimbs out = difference.1 ∧
      out.flags.cf = (s.regs.get .r12 == 0 && difference.2) ∧
      accumLimbs out = accumLimbs s ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rdi ∧
      out.rip = s.rip + 31#64 := by
  simp (config := {decide := true}) [subtract, execute, move_effect, step_sub_operand, step_sbb_operand,
    sub_borrow, sbb_borrow, live, fromReg, Ea.addr, Ea.offset,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc_q,
    Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, accumLimbs, diffLimbs, modulusLimbs, inputWord,
    subLimbs, BitVec.add_assoc]
  exact upper_borrow _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let out := execute select s
    accumLimbs out = (if s.flags.cf then accumLimbs s else diffLimbs s) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.rip = s.rip + 16#64 := by
  cases carry : s.flags.cf <;>
    simp (config := {decide := true}) [select, execute, accumLimbs, diffLimbs, X86.step, Cpu.stopped,
      live, Op.lockIllegal, Operand.locked, Cc.eval, carry, Cpu.readOperand, Cpu.setReg, Cpu.setRip,
      Cpu.getReg, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem reduction_effect (s : Cpu) (live : s.ms = none) :
    let out := execute (subtract ++ select) s
    accumLimbs out = reduceWide (accumLimbs s) (modulusLimbs s) (s.regs.get .r12) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.rip = s.rip + 47#64 := by
  simp only [execute, List.foldl_append]
  let difference := execute subtract s
  obtain ⟨diff, borrow, same, mem, active, stack, dest, pc⟩ := difference_effect s live
  obtain ⟨result, mem2, active2, stack2, dest2, pc2⟩ := select_effect difference active
  rw [borrow, same, diff] at result
  refine ⟨result, mem2.trans mem, active2, stack2.trans stack, dest2.trans dest, ?_⟩
  change (execute select difference).rip = _
  change difference.rip = _ at pc
  rw [pc2, pc, BitVec.add_assoc]
  rfl

end Crypto.P256.ModMul.X86_64
