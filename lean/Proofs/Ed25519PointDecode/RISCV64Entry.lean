import Proofs.Ed25519PointDecode.RISCV64Guard

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk callerEnter)

def readInput : List Op :=
  [scalar (.add 8 0 11) 2,
   scalar (.load .double 28 10 0) 4, scalar (.load .double 29 10 8) 4,
   scalar (.load .double 30 10 16) 4, scalar (.load .double 31 10 24) 4,
   scalar (.srli 9 31 63#6) 4, scalar (.slli 31 31 1#6) 2, scalar (.srli 31 31 1#6) 4]

def writeOrdinate : List Op :=
  [scalar (.store .double 28 2 0) 2, scalar (.store .double 29 2 8) 2,
   scalar (.store .double 30 2 16) 2, scalar (.store .double 31 2 24) 2]

theorem entry_decodes :
    (instructions.take 26).mapM decodeChunk = some (callerEnter 352 ++ readInput ++ writeOrdinate) := by
  decide +kernel

theorem readInput_effect (s : CPU) :
    let t := execute readInput s
    let ptr := s.reg 10#5
    let hi := s.mem.read64 (ptr + 24#64)
    t.pc = s.pc + 28#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 8#5 = s.reg 11#5 ∧ t.reg 28#5 = s.mem.read64 ptr ∧
    t.reg 29#5 = s.mem.read64 (ptr + 8#64) ∧ t.reg 30#5 = s.mem.read64 (ptr + 16#64) ∧
    t.reg 31#5 = (hi <<< 1) >>> 1 ∧ t.reg 9#5 = hi >>> 63 := by
  simp (config := { decide := true }) [execute, readInput, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, Crypto.RISCV64.CPU.advance, CPU.reg,
    Crypto.RISCV64.CPU.put, BitVec.add_assoc]

theorem writeOrdinate_effect (s : CPU) :
    let t := execute writeOrdinate s
    let sp := s.reg 2#5
    t.pc = s.pc + 8#64 ∧ t.regs = s.regs ∧
    t.mem = (((s.mem.write64 sp (s.reg 28#5)).write64
      (sp + 8#64) (s.reg 29#5)).write64 (sp + 16#64) (s.reg 30#5)).write64
      (sp + 24#64) (s.reg 31#5) := by
  simp [execute, writeOrdinate, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, CPU.reg, BitVec.add_assoc]

def preparedInput (s : CPU) : CPU := execute writeOrdinate (execute readInput s)

theorem preparedInput_range (s : CPU) :
    let ptr := s.reg 10#5
    let a := s.mem.read64 ptr
    let b := s.mem.read64 (ptr + 8#64)
    let c := s.mem.read64 (ptr + 16#64)
    let d := s.mem.read64 (ptr + 24#64)
    let value := assemble a.toNat b.toNat c.toNat d.toNat
    let t := preparedInput s
    (t.reg 9#5).toNat = value / 2 ^ 255 ∧
    (runRange t).pc = s.pc + (if PointEncode.prime ≤ value % 2 ^ 255 then 528#64 else 60#64) ∧
    (runRange t).mem = t.mem ∧ (runRange t).reg 2#5 = s.reg 2#5 := by
  obtain ⟨pcRead, _, spRead, _, aRead, bRead, cRead, dRead, sign⟩ := readInput_effect s
  obtain ⟨pcWrite, regs, _⟩ := writeOrdinate_effect (execute readInput s)
  have sameReg (r : BitVec 5) :
      (preparedInput s).reg r = (execute readInput s).reg r := by
    simp only [preparedInput, CPU.reg, regs]
  have masked : ((preparedInput s).reg 31#5).toNat < 2 ^ 63 := by
    rw [sameReg, dRead, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    omega
  have pc : (preparedInput s).pc = s.pc + 36#64 := by
    simp only [preparedInput, pcWrite, pcRead, BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨edge, mem, sp⟩ := runRange_effect (preparedInput s) masked
  dsimp only
  refine ⟨?_, ?_, mem, sp.trans ((sameReg _).trans spRead)⟩
  · rw [sameReg, sign]
    exact (split_top _ _ _ _).1.symm
  · rw [edge, pc, sameReg, sameReg, sameReg, sameReg]
    simp only [aRead, bRead, cRead, dRead, ← (split_top _ _ _ _).2]
    split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.Ed25519.PointDecode.RISCV64
