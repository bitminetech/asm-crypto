import Proofs.Ed25519Freeze.X86Code
import Proofs.Ed25519Freeze.WordReduction
import X86.Effects

namespace Crypto.Ed25519.Freeze.X86_64

open X86
open Crypto.X25519.Add (Word Words addLimbs)
open Crypto.X25519.Add.X86_64 (resultWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand add_carry adc_carry)

private theorem noMask (w : Word) : w &&& 0xffffffffffffffff#64 = w := by bv_kernel

def offsetWords (s : Cpu) : Words :=
  ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .rdx, s.regs.get .rsi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem addOffset_effect (s : Cpu) (live : s.ms = none) :
    let out := execute addOffset s
    offsetWords out = addSmall (resultWords s) 19 ∧ resultWords out = resultWords s ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 28 := by
  simp (config := {decide := true}) [execute, addOffset, copy, adcZero, step_mov_reg_reg, Live,
    step_add_operand, step_adc_operand, add_carry, adc_carry, live, Cpu.readOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, Size.mask, noMask,
    Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, offsetWords, resultWords, addSmall, addLimbs]

private theorem step_btr (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (btr63 r) s =
      let original := s.regs.get r
      let (pf, p) := s.undefBit
      let (af, a) := p.undefBit
      let (sf, n) := a.undefBit
      let (ofl, o) := n.undefBit
      let changed := o.setFlags { o.flags with cf := original.getLsbD 63, pf := pf, af := af, sf := sf, of := ofl }
      (changed.setReg .q r (clearTop original)).setRip (s.rip + 5) := by
  simp (config := {decide := true}) [btr63, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc,
    clearTop, Size.mask, noMask]

private theorem step_cmov_c (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step ⟨.cmov .b .q dst (.reg src), 4⟩ s =
      (s.setReg .q dst (if s.flags.cf then s.regs.get src else s.regs.get dst)).setRip (s.rip + 4) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cc.eval, Cpu.readOperand, Cpu.getReg]

private theorem read63 (w : Word) : w.getLsbD 63 = true ↔ topBit w = 1 := by
  rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [topBit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change 2 ^ 63 ≤ w.toNat ↔ w.toNat / 2 ^ 63 = 1
  have bound := w.isLt
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem select_effect (s : Cpu) (live : s.ms = none) :
    let out := execute select s
    resultWords out =
      (if topBit (offsetWords s).high = 1 then clearHigh (offsetWords s) else resultWords s) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 21 := by
  simp (config := {decide := true}) [execute, select, step_btr, step_cmov_c, live,
    Cpu.undefBit, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Value.writeView, Regs.get_set_same, Regs.get_set_ne,
    resultWords, offsetWords, clearHigh, BitVec.add_assoc]
  by_cases high : topBit (s.regs.get .rsi) = 1
  · have bit := (read63 (s.regs.get .rsi)).2 high
    simp_all
  · have bit : (s.regs.get .rsi).getLsbD 63 = false :=
      Bool.eq_false_iff.mpr fun b => high ((read63 (s.regs.get .rsi)).1 b)
    simp_all

private theorem top_cases (w : Word) : topBit w = 0 ∨ topBit w = 1 := by
  have bound := w.isLt
  have fit : (topBit w).toNat < 2 := by
    simp only [topBit, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  by_cases zero : (topBit w).toNat = 0
  · exact Or.inl (BitVec.eq_of_toNat_eq zero)
  · exact Or.inr (BitVec.eq_of_toNat_eq (show (topBit w).toNat = 1 by omega))

private theorem imul_top (w : Word) :
    (Value.imulPair .q (topBit w) 19).1 = topBit w * 19 := by
  rcases top_cases w with h | h <;> rw [h] <;> decide

private theorem step_shr (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (shr63 r) s =
      let before := s.regs.get r
      let value := topBit before
      let (cf, afterCF) := s.undefBit
      let (ofl, afterOF) := afterCF.undefBit
      let (af, afterAF) := afterOF.undefBit
      let changed := afterAF.setFlags (Flags.shiftFlags .shr .q before value 63 cf ofl af s.flags)
      (changed.setReg .q r value).setRip (s.rip + 4) := by
  simp (config := {decide := true}) [shr63, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Flags.shiftCount, topBit]

private def foldPrefix : List Instr :=
  [copy .rax .r11, shr63 .rax, btr63 .r11, ⟨.imulr .q .rax (.reg .rax) (some 19), 4⟩]

private def foldAdd : List Instr :=
  [⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩, adcZero .r9, adcZero .r10, adcZero .r11]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem foldPrefix_effect (s : Cpu) (live : s.ms = none) :
    let out := execute foldPrefix s
    out.regs.get .rax = topBit (resultWords s).high * 19 ∧
      resultWords out = clearHigh (resultWords s) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 16 := by
  simp (config := {decide := true}) [execute, foldPrefix, copy, step_mov_reg_reg, step_shr, step_btr, step_imulr,
    imulrEncodable, Operand.locked, Live, live, Cpu.undefBit, Cpu.readOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Size.mask, noMask, Regs.get_set_same, Regs.get_set_ne,
    resultWords, clearHigh, BitVec.add_assoc]
  exact imul_top _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem foldAdd_effect (s : Cpu) (live : s.ms = none) :
    let out := execute foldAdd s
    resultWords out = addSmall (resultWords s) (s.regs.get .rax) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 15 := by
  simp (config := {decide := true}) [execute, foldAdd, adcZero, step_add_operand, step_adc_operand,
    add_carry, adc_carry, live, Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Value.writeView, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc,
    resultWords, addSmall, addLimbs]

theorem fold_effect (s : Cpu) (live : s.ms = none) :
    let out := execute fold s
    resultWords out = foldWords (resultWords s) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 31 := by
  have sequence : execute fold s = execute foldAdd (execute foldPrefix s) := rfl
  dsimp only
  rw [sequence]
  let arithmeticBody := execute foldPrefix s
  obtain ⟨mask, limbs, dest, stack, mem, running, rip⟩ := foldPrefix_effect s live
  obtain ⟨answer, dst, rsp, memory, status, next⟩ := foldAdd_effect arithmeticBody running
  refine ⟨?_, dst.trans dest, rsp.trans stack, memory.trans mem, status, ?_⟩
  · change arithmeticBody.regs.get .rax = _ at mask
    change resultWords arithmeticBody = _ at limbs
    change resultWords (execute foldAdd arithmeticBody) = _
    rw [answer, mask, limbs, foldWords]
  · change arithmeticBody.rip = _ at rip
    change (execute foldAdd arithmeticBody).rip = _
    rw [next, rip, BitVec.add_assoc]
    rfl

end Crypto.Ed25519.Freeze.X86_64
