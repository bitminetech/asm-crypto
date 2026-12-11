import Proofs.X25519.LinkedLayout
import Models.X25519LadderImage
import Proofs.Ed25519Freeze.X86Arithmetic
import Proofs.Ed25519Freeze.RISCV64Arithmetic
import Proofs.Poly1305.RISCV64Init

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.X25519.Add.X86_64 (resultWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Ed25519.Freeze (reduceWords addSmall clearHigh clearTop topBit)
open Crypto.X25519.Add (Word Words addLimbs)
open Crypto.Poly1305.X86_64 (step_mov step_add_operand step_adc_operand add_carry adc_carry)
open Crypto.Ed25519.Freeze.X86_64 (copy adcZero btr63 fold fold_effect)

def addOffset : List Instr :=
  [copy .rax .r8, copy .rcx .r9, copy .rdx .r10, copy .rsi .r11,
   ⟨.bin .add .q (.reg .rax) (.imm 19), 4⟩, adcZero .rcx, adcZero .rdx, adcZero .rsi]

def select : List Instr :=
  [btr63 .rsi, ⟨.cmov .b .q .r8 (.reg .rax), 4⟩, ⟨.cmov .b .q .r9 (.reg .rcx), 4⟩,
   ⟨.cmov .b .q .r10 (.reg .rdx), 4⟩, ⟨.cmov .b .q .r11 (.reg .rsi), 4⟩]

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

def reduction : List Instr := fold ++ fold ++ addOffset ++ select

theorem reduction_decodes :
    ((instructions.drop 159).take 29).mapM decodeChunk = some reduction := by
  decide +kernel

attribute [local irreducible] execute

theorem reduction_effect (s : Cpu) (live : s.ms = none) :
    let out := execute reduction s
    resultWords out = reduceWords (resultWords s) ∧
      out.ms = none ∧ out.mem = s.mem ∧
      out.regs.get .rsp = s.regs.get .rsp := by
  let first := execute fold s
  let second := execute fold first
  let offset := execute addOffset second
  obtain ⟨one, _, sp1, mem1, live1, _⟩ := fold_effect s live
  obtain ⟨two, _, sp2, mem2, live2, _⟩ := fold_effect first live1
  obtain ⟨moved, retained, _, sp3, mem3, live3, _⟩ := addOffset_effect second live2
  obtain ⟨chosen, _, sp4, mem4, live4, _⟩ := select_effect offset live3
  simp only [reduction, List.append_assoc, execute_append]
  refine ⟨?_, live4, mem4.trans (mem3.trans (mem2.trans mem1)), sp4.trans (sp3.trans (sp2.trans sp1))⟩
  rw [chosen, moved, retained, two, one, reduceWords]

end Crypto.X25519.Ladder.X86_64

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute execute_append scalar)
open Crypto.X25519.Add (Words)
open Crypto.Ed25519.Freeze (reduceWords)
open Crypto.Ed25519.Freeze.RISCV64 (fold addOffset select fold_effect addOffset_effect select_effect outputWords)

def scale19 : Op := scalar (.addi 6 0 19) 2

def foldWithScale : List Op := fold.take 3 ++ [scale19] ++ fold.drop 3

def reduction : List Op := foldWithScale ++ foldWithScale ++ addOffset ++ select

private theorem fold_with_scale (s : CPU) :
    outputWords (execute foldWithScale s) = Crypto.Ed25519.Freeze.foldWords (outputWords s) := by
  let ready := s.put 6 19
  have set : ready.reg 6 = 19 := by simp [ready]
  have folded := (fold_effect ready set).1
  have sameInput : outputWords ready = outputWords s := by simp [outputWords, ready, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  rw [sameInput] at folded
  have final : outputWords (execute foldWithScale s) = outputWords (execute fold ready) := by
    simp (config := {decide := true}) [foldWithScale, fold, scale19, ready, execute, outputWords, scalar, Op.step, Crypto.X25519.Add.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.advance]
  exact final.trans folded

theorem reduction_decodes :
    ((instructions.drop 168).take 47).mapM Crypto.Poly1305.RISCV64.decodeChunk = some reduction := by decide +kernel

attribute [local irreducible] execute

theorem reduction_effect (s : CPU) : outputWords (execute reduction s) = reduceWords (outputWords s) := by
  simp only [reduction, List.append_assoc, execute_append]
  rw [select_effect, (addOffset_effect _).1, (addOffset_effect _).2, fold_with_scale, fold_with_scale, reduceWords]

end Crypto.X25519.Ladder.RISCV64
