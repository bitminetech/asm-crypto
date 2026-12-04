import Proofs.X25519.LinkedLayout
import Proofs.X25519.Specification
import Proofs.Ed25519Freeze.RISCV64Arithmetic
import Proofs.X25519Add.RISCV64Serial

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.Ed25519.Freeze.RISCV64 (outputWords)
open Crypto.X25519.Add.RISCV64 (writeWords)

def computeProbe : List Op :=
  [scalar (.or 5 13 14) 4, scalar (.or 5 5 15) 4, scalar (.or 5 5 16) 4, scalar (.addi 10 0 7) 2]

def skipOutput : Op := scalar (.branch .eq 5 0 22) 4

def commitOutput : List Op :=
  [scalar (.store .double 13 18 0) 4, scalar (.store .double 14 18 8) 4,
   scalar (.store .double 15 18 16) 4, scalar (.store .double 16 18 24) 4, scalar (.addi 10 0 0) 2]

def extend (i : Op) : Invert.RISCV64.Op := .core (.core i)

theorem output_bytes :
    ((instructions.drop 215).take 10).mapM decodeChunk =
      some ((computeProbe ++ [skipOutput] ++ commitOutput).map extend) := by decide +kernel

set_option maxRecDepth 8192 in
theorem computeProbe_effect (s : CPU) :
    let out := execute computeProbe s
    out.reg 5 = zeroProbe (outputWords s) ∧ out.reg 10 = 7 ∧ out.reg 18 = s.reg 18 ∧
      outputWords out = outputWords s ∧ out.reg 2 = s.reg 2 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 14 := by
  simp (config := {decide := true}) [computeProbe, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, outputWords, zeroProbe, BitVec.or_assoc, BitVec.add_assoc]

theorem skipOutput_effect (s : CPU) :
    skipOutput.step s = {s with pc := if s.reg 5 = 0#64 then s.pc + 22 else s.pc + 4} := by
  simp only [skipOutput, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg]
  by_cases h : s.regs[5] = 0#64 <;> simp [h]


set_option maxRecDepth 8192 in
theorem commitOutput_effect (s : CPU) :
    let out := execute commitOutput s
    out.mem = writeWords s (s.reg 18) (outputWords s) ∧
      out.reg 10 = 0 ∧ out.reg 2 = s.reg 2 ∧ out.pc = s.pc + 18 := by
  simp (config := {decide := true}) [commitOutput, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, outputWords, writeWords, BitVec.add_assoc]

def finishOutput (s : CPU) : CPU :=
  let before := execute computeProbe s
  let after := skipOutput.step before
  if before.reg 5 = 0#64 then after else execute commitOutput after

attribute [local irreducible] execute

theorem finishOutput_effect (s : CPU) :
    let out := finishOutput s
    out.mem = (if zeroProbe (outputWords s) = 0#64 then s.mem else
      writeWords s (s.reg 18) (outputWords s)) ∧
    out.reg 10 = (if zeroProbe (outputWords s) = 0#64 then 7 else 0) ∧
    out.reg 2 = s.reg 2 ∧ out.pc = s.pc + 36 := by
  let tested := execute computeProbe s
  let next := skipOutput.step tested
  obtain ⟨probe, status, dst, words, sp, memory, testedPC⟩ := computeProbe_effect s
  have selected : finishOutput s = if tested.reg 5 = 0#64 then next
      else execute commitOutput next := rfl
  change (finishOutput s).mem = _ ∧ _
  rw [selected]
  by_cases zero : zeroProbe (outputWords s) = 0#64
  · have testedZero : tested.reg 5 = 0#64 := probe.trans zero
    have go : next = {tested with pc := tested.pc + 22} := by
      unfold next
      rw [skipOutput_effect, if_pos testedZero]
    simp only [if_pos testedZero, if_pos zero, go]
    refine ⟨memory, status, sp, ?_⟩
    change tested.pc + 22 = s.pc + 36
    rw [show tested.pc = s.pc + 14 from testedPC, BitVec.add_assoc]
    rfl
  · have testedOther : tested.reg 5 ≠ 0#64 := fun h => zero (probe.symm.trans h)
    have go : next = {tested with pc := tested.pc + 4} := by
      unfold next
      rw [skipOutput_effect, if_neg testedOther]
    simp only [if_neg testedOther, if_neg zero]
    obtain ⟨stores, result, keptSP, nextPC⟩ := commitOutput_effect next
    refine ⟨?_, result, keptSP.trans ?_, ?_⟩
    · rw [stores, go]
      unfold writeWords
      change ((((tested.mem.write64 (tested.reg 18) (outputWords tested).low).write64
        (tested.reg 18 + 8) (outputWords tested).midLow).write64
        (tested.reg 18 + 16) (outputWords tested).midHigh).write64
        (tested.reg 18 + 24) (outputWords tested).high) = _
      rw [show tested.mem = s.mem from memory, show tested.reg 18 = s.reg 18 from dst,
        show outputWords tested = outputWords s from words]
    · rw [go]
      exact sp
    · rw [nextPC, go]
      change tested.pc + 4 + 18 = s.pc + 36
      rw [show tested.pc = s.pc + 14 from testedPC, BitVec.add_assoc, BitVec.add_assoc]
      rfl

end Crypto.X25519.Ladder.RISCV64
