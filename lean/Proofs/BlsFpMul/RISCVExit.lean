import Proofs.BlsFpMul.RISCVEntry
import Proofs.BlsFpSub.WordBridge
import Proofs.ModularAdd.RISCVEffects

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (flagValue scalar)
open Crypto.BlsFpNeg (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub)

def accumLimbs (s : CPU) : Words := ⟨s.reg 5, s.reg 6, s.reg 7, s.reg 28, s.reg 29, s.reg 30⟩
def differenceLimbs (s : CPU) : Words := ⟨s.reg 13, s.reg 14, s.reg 15, s.reg 16, s.reg 17, s.reg 8⟩
def readLimbs (m : Crypto.RISCV64.Memory) (base : Word) : Words :=
  ⟨m.read64 base, m.read64 (base + 8#64), m.read64 (base + 16#64),
   m.read64 (base + 24#64), m.read64 (base + 32#64), m.read64 (base + 40#64)⟩

def subtractCode : List Op := exit.take 37
def selectCode : List Op := (exit.drop 37).take 20
def storeCode : List Op := (exit.drop 57).take 6
def restoreCode : List Op := exit.drop 63

set_option maxRecDepth 16000 in
set_option maxHeartbeats 11000000 in
theorem subtract_effect (s : CPU) :
    let diff := subLimbs (accumLimbs s) (readLimbs s.mem (s.reg 23))
    let out := execute subtractCode s
    differenceLimbs out = diff.1 ∧ out.reg 20 = flagWord diff.2 ∧
      accumLimbs out = accumLimbs s ∧ out.reg 9 = s.reg 9 ∧ out.reg 2 = s.reg 2 ∧
      out.reg 10 = s.reg 10 ∧ out.mem = s.mem := by
  have zero : s.reg 0#5 = flagWord false := rfl
  simp (config := {decide := true}) [subtractCode, exit, subtractWord, argumentLanes, accumulatorLanes, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, accumLimbs, differenceLimbs, readLimbs, subLimbs, zero,
    -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, repeated_sub, true_and]
  simp only [Crypto.BlsFpSub.subWord_agrees, true_and, and_true]

private theorem mask_choice (a b : Word) (keep : Bool) :
    a ^^^ ((b ^^^ a) &&& (flagWord keep + 18446744073709551615#64)) = if keep then a else b := by
  cases keep
  · have mask : flagWord false + 18446744073709551615#64 = BitVec.allOnes 64 := by decide +kernel
    rw [mask, BitVec.and_allOnes, BitVec.xor_comm b a, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rfl
  · have mask : flagWord true + 18446744073709551615#64 = 0#64 := by decide +kernel
    rw [mask, BitVec.and_zero, BitVec.xor_zero]
    rfl

private def selectLimb (old new : Crypto.RISCV64.Reg) : List Op :=
  [scalar (.xor 22 new old) 4, scalar (.and 22 22 21) 4, scalar (.xor old old 22) 4]

private theorem select_shape : selectCode =
    [.sltu 21 9 20, scalar (.addi 21 21 (-1)) 2] ++
     selectLimb 5 13 ++ selectLimb 6 14 ++ selectLimb 7 15 ++ selectLimb 28 16 ++ selectLimb 29 17 ++ selectLimb 30 8 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7500000 in
theorem select_effect (s : CPU) (borrow : Bool) (high : s.reg 9#5 = 0#64)
    (flag : s.reg 20#5 = flagWord borrow) :
    let out := execute selectCode s
    accumLimbs out = (if borrow then accumLimbs s else differenceLimbs s) ∧
      out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 ∧ out.mem = s.mem := by
  have check : (if (s.reg 9#5).toNat < (s.reg 20#5).toNat then 1#64 else 0#64) = flagWord borrow := by
    rw [high, flag]
    cases borrow <;> decide +kernel
  simp (config := {decide := true}) only [select_shape, selectLimb, execute, scalar, Op.step, List.foldl_cons, List.foldl_nil,
    List.cons_append, List.nil_append,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, accumLimbs, differenceLimbs, check,
    mask_choice, Bool.false_eq_true, if_false, if_true, true_and, and_true]
  have exactCheck : (if (s.reg 9).toNat < (s.reg 20).toNat then (1 : Word) else 0) = flagWord borrow := check
  have exactMask (a b : Word) : a ^^^ ((b ^^^ a) &&& (flagWord borrow + (-1 : Word))) =
      if borrow then a else b := mask_choice a b borrow
  simp only [exactCheck, exactMask]
  cases borrow <;> rfl

end Crypto.BlsFpMul.RISCV64
