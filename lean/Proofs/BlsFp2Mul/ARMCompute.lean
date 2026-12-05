import Proofs.BlsFp2Mul.ARMMaskedAdd
import Proofs.BlsFp2Mul.ARMMemory

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (modulus)

def stackWords (s : Arm64.State) (off : Nat) : List Word :=
  readWords s.mem (s.sp + BitVec.ofNat 64 off) 12

abbrev StackReadable (s : Arm64.State) (off : Nat) :=
  ReadWords s.mem (s.sp + BitVec.ofNat 64 off) 12

def imaginaryCode : List Arm64.Instr :=
  ((stackLoadWide 192 ++ stackSubtractWide 0) ++ stackSubtractWide 96) ++
    (redcCode ++ (subtractModulus ++ selectReduced))

def realCode : List Arm64.Instr :=
  (((stackLoadWide 0 ++ stackSubtractWide 96) ++ maskSquared) ++ addMaskedSquared) ++
    (redcCode ++ (subtractModulus ++ selectReduced))

attribute [local irreducible] runDecoded

private theorem Stable.stack_words {s t : Arm64.State} (h : Stable s t) (off : Nat) :
    stackWords t off = stackWords s off := by simp only [stackWords, h.memory, h.stack]

private theorem Stable.stack_read {s t : Arm64.State} (h : Stable s t) (off : Nat)
    (grant : StackReadable s off) : StackReadable t off := by
  unfold StackReadable
  rwa [h.memory, h.stack]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8500000 in
theorem compute_imaginary (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (constant : Constants s) (a b c : Nat)
    (product0 : pack (stackWords s 0) = a) (product1 : pack (stackWords s 96) = b)
    (product2 : pack (stackWords s 192) = c)
    (nonnegative : a + b ≤ c) (small : c - a - b < 2 * modulus * modulus)
    (first : StackReadable s 0) (second : StackReadable s 96) (cross : StackReadable s 192) :
    let out := runDecoded imaginaryCode s
    pack (wideWords out 6) = finishWide (c - a - b) ∧ Stable s out := by
  let loaded := runDecoded (stackLoadWide 192) s
  let diff0 := runDecoded (stackSubtractWide 0) loaded
  let diff1 := runDecoded (stackSubtractWide 96) diff0
  obtain ⟨loadedWords, into⟩ := load_wide s 192 align cross
  have loadedWords : wideWords loaded 0 = stackWords s 192 := loadedWords
  obtain ⟨d0, _, frame0⟩ := subtract_wide loaded 0 (into.stack ▸ align) (into.stack_read 0 first)
  have d0 : wideWords diff0 0 = (subtractWords (wideWords loaded 0) (stackWords loaded 0) false).1 := d0
  have lower : pack (wideWords diff0 0) = c - a := by
    rw [d0, subtractWords_no_borrow _ _ (by simp [wideWords, wideRegisters, stackWords, readWords_length]) (by
      rw [into.stack_words, product0, loadedWords, product2]; omega),
      into.stack_words, product0, loadedWords, product2]
  have firstFrame := into.trans frame0
  obtain ⟨d1, _, frame1⟩ := subtract_wide diff0 96 (firstFrame.stack ▸ align)
    (firstFrame.stack_read 96 second)
  have d1 : wideWords diff1 0 = (subtractWords (wideWords diff0 0) (stackWords diff0 96) false).1 := d1
  have full : pack (wideWords diff1 0) = c - a - b := by
    rw [d1, subtractWords_no_borrow _ _ (by simp [wideWords, wideRegisters, stackWords, readWords_length]) (by
      rw [firstFrame.stack_words, product1, lower]; omega),
      firstFrame.stack_words, product1, lower]
  have preserved := firstFrame.trans frame1
  obtain ⟨answer, final⟩ := reduction_canonical diff1 (preserved.constants constant) (by rwa [full])
  change pack (wideWords (runDecoded imaginaryCode s) 6) = _ ∧ _
  simp only [imaginaryCode, run_append] at answer final ⊢
  exact ⟨answer.trans (congrArg finishWide full), preserved.trans final⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8500000 in
theorem compute_real (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (constant : Constants s) (a b : Nat)
    (product0 : pack (stackWords s 0) = a) (product1 : pack (stackWords s 96) = b)
    (first : StackReadable s 0) (second : StackReadable s 96)
    (aSmall : a < modulus * modulus) (bSmall : b < modulus * modulus)
    (pSquared : Word) (pool : ReadWords s.mem pSquared 12)
    (value : pack (readWords s.mem pSquared 12) = modulus * modulus)
    (maskPC : (runDecoded (stackSubtractWide 96) (runDecoded (stackLoadWide 0) s)).pc +
      BitVec.ofNat 64 (arm64ModulusSquaredOffset - 858*4) = pSquared) :
    let out := runDecoded realCode s
    pack (wideWords out 6) = finishWide
      (if b ≤ a then a - b else a + modulus * modulus - b) ∧ Stable s out := by
  let loaded := runDecoded (stackLoadWide 0) s
  let diff := runDecoded (stackSubtractWide 96) loaded
  let mask := runDecoded maskSquared diff
  let corrected := runDecoded addMaskedSquared mask
  obtain ⟨words, frame0⟩ := load_wide s 0 align first
  have words : wideWords loaded 0 = stackWords s 0 := words
  obtain ⟨raw, borrow, frame1⟩ := subtract_wide loaded 96 (frame0.stack ▸ align)
    (frame0.stack_read 96 second)
  let rawDiff := subtractWords (wideWords loaded 0) (stackWords loaded 96) false
  have raw : wideWords diff 0 = rawDiff.1 := raw
  have borrow : diff.pstate.c = !rawDiff.2 := borrow
  obtain ⟨maskValue, poolPtr, sameWords, frame2⟩ := mask_squared diff
  have maskValue : mask.readReg64 .x22 = (if rawDiff.2 then BitVec.allOnes 64 else 0) := by
    simpa only [borrow, Bool.not_not] using maskValue
  have poolPtr : mask.readReg64 .x1 = pSquared := poolPtr.trans maskPC
  have untilMask := (frame0.trans frame1).trans frame2
  have poolReadable : ReadWords mask.mem (mask.readReg64 .x1) 12 := by
    rw [poolPtr, untilMask.memory]
    exact pool
  obtain ⟨added, frame3⟩ := add_masked mask rawDiff.2 maskValue poolReadable
  have added : wideWords corrected 0 = (Crypto.Kzg.FrMul.addWords (wideWords mask 0)
    (maskCorrection rawDiff.2 (readWords mask.mem (mask.readReg64 .x1) 12)) false).1 := added
  have result : pack (wideWords corrected 0) = if b ≤ a then a-b else a + modulus*modulus - b := by
    rw [added, sameWords, raw, poolPtr, untilMask.memory]
    have full := correct_subtraction (wideWords loaded 0) (stackWords loaded 96) (readWords s.mem pSquared 12)
      rfl (readWords_length _ _ _) (readWords_length _ _ _)
      (by rwa [words, product0]) (by rwa [frame0.stack_words, product1]) value
    have leftVal : pack (wideWords loaded 0) = a := (congrArg pack words).trans product0
    have rightVal : pack (stackWords loaded 96) = b := (congrArg pack (frame0.stack_words 96)).trans product1
    rw [← leftVal, ← rightVal]
    exact full
  have bound : pack (wideWords corrected 0) < 2 * modulus * modulus := by
    rw [result, Nat.mul_assoc]
    split <;> omega
  have preserved := untilMask.trans frame3
  obtain ⟨answer, final⟩ := reduction_canonical corrected (preserved.constants constant) bound
  change pack (wideWords (runDecoded realCode s) 6) = _ ∧ _
  simp only [realCode, run_append] at answer final ⊢
  exact ⟨answer.trans (congrArg finishWide result), preserved.trans final⟩

end Crypto.BlsFp2Mul.ARM64
