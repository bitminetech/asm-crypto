import Proofs.BlsFp12Frobenius.X86Code
import Proofs.X86_64.Header
import Mathlib.Tactic.IntervalCases

namespace Crypto.BlsFp12Frobenius.X86_64

open X86
open Crypto.X86_64 (trunc32)

private theorem trunc16 (v : Val) : Value.trunc .w v = (v.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.trunc, BitVec.getLsbD_and, Size.mask_getLsbD, Size.bits,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Bool.and_comm]
  rfl

def load16 (m : Mem) (address : Val) : BitVec 16 :=
  m.read (address + 1#64) ++ m.read address

private theorem word_concat (hi lo : BitVec 8) :
    (((hi.setWidth 16) <<< 8).setWidth 64 ||| lo.setWidth 64) = (hi ++ lo).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fits
  interval_cases i <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append] <;> simp (config := {decide := true})

private theorem index_unlocked (off : Val) : (indexOperand off).lock = false := rfl

theorem position_load_step (s : Cpu) (live : s.ms = none) :
    X86.step positionLoad s =
      {s with
        regs := s.regs.set .r14 ((load16 s.mem ((indexOperand 0).addr s (s.rip + 5#64))).setWidth 64)
        rip := s.rip + 5#64} := by
  simp [positionLoad, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView, trunc16, trunc32, load16, index_unlocked, word_concat]

theorem degree_load_step (s : Cpu) (live : s.ms = none) :
    X86.step degreeLoad s =
      {s with
        regs := s.regs.set .r15 ((load16 s.mem ((indexOperand 2).addr s (s.rip + 6#64))).setWidth 64)
        rip := s.rip + 6#64} := by
  simp [degreeLoad, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView, trunc16, trunc32, load16, index_unlocked, word_concat]

end Crypto.BlsFp12Frobenius.X86_64
