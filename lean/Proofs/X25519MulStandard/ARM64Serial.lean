import Proofs.X25519MulStandard.ARM64Entry
import Proofs.X25519MulStandard.ARM64StackProduct
import Proofs.X25519MulStandard.ARM64StackIO

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (Word Words ofLE_words)
open Crypto.X25519.Add.ARM64 (readWords storeWords leftWords rightWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_canRead writeWords_canWrite)

def scratch (s : Arm64.State) : Word := s.sp - 64

def inputLeft (s : Arm64.State) : Words := readWords s.mem (s.readReg64 .x0)

def inputRight (s : Arm64.State) : Words := readWords s.mem (s.readReg64 .x1)

def stackImage (s : Arm64.State) : Arm64.Memory :=
  writeWords s.mem (scratch s) (productWord (inputLeft s) (inputRight s)) 8

def resultWords (s : Arm64.State) : Words :=
  finishReduction (lowProductWords (inputLeft s) (inputRight s)) (highProductWords (inputLeft s) (inputRight s))

theorem result_reference (s : Arm64.State) :
    RepresentsProduct (inputLeft s).bytes (inputRight s).bytes (resultWords s).bytes := by
  unfold RepresentsProduct resultWords
  rw [ofLE_words, finish_reduction_value, product_words_value, reduction_residue]
  simp only [productReference, ofLE_words]

theorem stack_words (m : Arm64.Memory) (p : Word) (a b : Words) :
    readWords (writeWords m p (productWord a b) 8) p = lowProductWords a b ∧
    readWords (writeWords m p (productWord a b) 8) (p + 32) = highProductWords a b := by
  have word (i : Fin 8) := writeWords_word m p (productWord a b) 8 i.val i.isLt (by decide)
  have w0 := word 0
  have w1 := word 1
  have w2 := word 2
  have w3 := word 3
  have w4 := word 4
  have w5 := word 5
  have w6 := word 6
  have w7 := word 7
  simp (config := {decide := true}) at w0 w1 w2 w3 w4 w5 w6 w7
  simp [readWords, lowProductWords, highProductWords, BitVec.add_assoc, w0, w1, w2, w3, w4, w5, w6, w7]

theorem scratch_aligned (sp : Word) (ha : (sp &&& 15#64) = 0#64) :
    ((sp - 64#64) &&& 15#64) = 0#64 := by
  have masked (w : Word) : w &&& 15#64 = 0#60 ++ w.setWidth 4 :=
    BitVec.and_setWidth_allOnes 60 4 w
  rw [masked] at ha ⊢
  have low := congrArg (BitVec.setWidth 4) ha
  rw [BitVec.setWidth_append_eq_right, BitVec.setWidth_zero] at low
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide : 4 ≤ 64), low]
  change (0#60 ++ (0#4 + 0#4)) = 0#64
  exact BitVec.zero_append_zero

structure SerialResult (s t : Arm64.State) : Prop where
  memory : t.mem = storeWords (stackImage s) (s.readReg64 .x2) (resultWords s)
  stack : t.sp = s.sp
  ret : t.pc = s.readReg64 .lr
  status : t.status = s.status
  success : t.readReg64 .x0 = 0

set_option maxRecDepth 16384 in
theorem serial_effect (s : Arm64.State) (ops : Operands s) (aligned : s.spAligned = true)
    (rwStack : StackRead s.mem (scratch s) ∧ StackWrite s.mem (scratch s)) :
    SerialResult s (runDecoded program s) := by
  let a := runDecoded entry s
  let b := runDecoded product a
  let c := runDecoded readProduct b
  let d := runDecoded reduction c
  have pa : a.spAligned = true := by
    unfold Arm64.State.spAligned at *
    rw [(entry_effect s ops).2.2.2.1]
    simpa only [beq_iff_eq] using scratch_aligned _ (beq_iff_eq.mp aligned)
  obtain ⟨aAcc, aLeft, aRight, aSP, aMem, aDest, aRet, aStatus⟩ := entry_effect s ops
  have aWrite : StackWrite a.mem a.sp := by rw [aMem, aSP]; exact rwStack.2
  have aZero : (readAccumulator a).value = 0 := by rw [aAcc]; rfl
  obtain ⟨bMem, bFrame⟩ := product_effect a aZero pa aWrite
  have scratchMem : b.mem = stackImage s := by
    rw [bMem, aMem, aSP, aLeft, aRight]
    rfl
  have scratchSP : b.sp = scratch s := bFrame.stack.trans aSP
  have bAlign : b.spAligned = true := by
    unfold Arm64.State.spAligned at *
    rw [bFrame.stack]
    exact pa
  have bRead : StackRead b.mem b.sp := by
    rw [scratchMem, scratchSP]
    intro i
    exact writeWords_canRead _ _ _ _ _ _ (rwStack.1 i)
  obtain ⟨cLow, cHigh, cMem, cSP, cDest, cRet, cStatus⟩ := read_product_effect b bAlign bRead
  have extracted := stack_words s.mem (scratch s) (inputLeft s) (inputRight s)
  have dWords : leftWords d = resultWords s := by
    rw [reduction_effect, cLow, cHigh, scratchMem, scratchSP, stackImage, extracted.1, extracted.2]
    rfl
  obtain ⟨dMem, dSP, dDest, dRet, dStatus⟩ := reduction_frame c
  have dMemory : d.mem = stackImage s := dMem.trans (cMem.trans scratchMem)
  have dStack : d.sp = scratch s := dSP.trans (cSP.trans scratchSP)
  have dOutput : d.readReg64 .x2 = s.readReg64 .x2 :=
    dDest.trans (cDest.trans ((bFrame.regs.regs 2 (by decide)).trans aDest))
  have dLink : d.readReg64 .lr = s.readReg64 .lr :=
    dRet.trans (cRet.trans ((bFrame.regs.regs 30 (by decide)).trans aRet))
  have dLive : d.status = s.status := dStatus.trans (cStatus.trans (bFrame.status.trans aStatus))
  have outWrite (i : Fin 4) :
      d.mem.canWrite (d.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [dMemory, dOutput, stackImage, writeWords_canWrite]
    exact ops.writable i
  obtain ⟨outMem, outSP, outRet, outStatus, success⟩ := exit_effect d outWrite
  have assembled : program = entry ++ product ++ readProduct ++ reduction ++ exit := by
    simp only [program, reduction, List.append_assoc]
  rw [assembled]
  simp only [run_append]
  change SerialResult s (runDecoded exit d)
  exact ⟨by rw [outMem, dMemory, dOutput, dWords], by rw [outSP, dStack, scratch]; exact BitVec.sub_add_cancel _ _,
    outRet.trans dLink, outStatus.trans dLive, success⟩

end Crypto.X25519.Mul.Standard.ARM64
