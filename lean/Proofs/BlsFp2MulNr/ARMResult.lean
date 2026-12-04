import Proofs.BlsFp2MulNr.ARMComposition
import Proofs.BlsFp2MulNr.ARMCopy

namespace Crypto.BlsFp2MulNr.ARM64

open Crypto.X25519.Add (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside
  slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget Copied)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add caller_outside_delta)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside writeWords_canRead writeWords_canWrite frameMem)

set_option maxRecDepth 18000

def atCopy (s : Arm64.State) := runDecoded copyStart (afterAdd s)
def afterCopy (s : Arm64.State) := runDecoded copy (atCopy s)

theorem copy_args (s : Arm64.State) :
    let t := runDecoded copyStart s
    pairSource t = s.sp ∧ pairTarget t = s.readReg64 .x19 ∧ t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧ t.status = s.status ∧ t.sp = s.sp := by
  simp (config := {decide := true}) [copyStart, addImm, pairSource, pairTarget, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

structure CopyAccess (s : Arm64.State) : Prop where
  readTemp : Reads s.mem (temporary s)
  writeLow : Writes s.mem (output s)

structure CopiedResult (s : Arm64.State) : Prop where
  memory : (afterCopy s).mem = copyWords (afterAdd s).mem (output s) (temporary s) 6
  cursor : (afterCopy s).pc = s.pc + 104#64
  live : (afterCopy s).status = s.status
  stack : (afterCopy s).sp = temporary s

theorem scratch_slice (s : Arm64.State) : slice (stack s) 0 48 = field (temporary s) := by
  simp [slice, stack, field]

theorem low_slice (addr : Word) : slice (extension addr) 0 48 = field addr := by
  simp [slice, extension, field]

theorem copy_effect (s : Arm64.State) (b : Boundary s) (a : CopyAccess s) (p : Added s) : CopiedResult s := by
  obtain ⟨src, dst, mem, time, live, stack⟩ := copy_args (afterAdd s)
  have srcEq : pairSource (atCopy s) = temporary s := src.trans p.stack
  have dstEq : pairTarget (atCopy s) = output s := dst.trans p.savedDst
  have data : (atCopy s).mem = (afterAdd s).mem := mem
  have srcFit : (field (temporary s)).Valid := scratch_slice s ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide)
  have dstFit : (field (output s)).Valid := low_slice (output s) ▸
    slice_valid _ 0 48 b.outputs (by change 0+48 ≤ 96; decide) (by decide)
  have separate : (field (output s)).Disjoint (field (temporary s)) := by
    rw [← scratch_slice, ← low_slice]
    intro addr hit
    exact b.stackOutput addr
      ⟨slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide) addr hit.2,
       slice_inside _ 0 48 b.outputs (by change 0+48 ≤ 96; decide) (by decide) addr hit.1⟩
  have read : ∀ i : Fin 6, (atCopy s).mem.canRead (pairSource (atCopy s) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [data, srcEq, p.memory, Nat.mul_comm]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (a.readTemp i)))
  have write : ∀ i : Fin 6, (atCopy s).mem.canWrite (pairTarget (atCopy s) + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [data, dstEq, p.memory, Nat.mul_comm, writeWords, writeWords_canWrite, writeWords, writeWords_canWrite,
      frameMem, writeWords_canWrite]
    exact a.writeLow i
  have effect : Copied (atCopy s) (afterCopy s) 3 :=
    copy_prefix _ (dstEq.symm ▸ dstFit) (srcEq.symm ▸ srcFit)
      (.inr (dstEq.symm ▸ srcEq.symm ▸ separate)) read write 3 (by decide)
  refine ⟨?_, ?_, effect.live.trans (live.trans p.live), effect.stack.trans (stack.trans p.stack)⟩
  · rw [effect.memory, data, dstEq, srcEq]
  · have time' : (atCopy s).pc = (afterAdd s).pc + 8#64 := time
    rw [effect.pc, time', p.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl

private theorem read_written (m : Arm64.Memory) (addr : Word) (value : Words) :
    readWords (writeWords m addr value) addr = value := by
  apply words_from_read
  intro i
  exact writeWords_word _ _ (nthWord value) 6 i.val i.isLt (by decide)

private theorem read_word (m : Arm64.Memory) (p : Word) (i : Fin 6) :
    nthWord (readWords m p) i.val = m.read64 (p + BitVec.ofNat 64 (8*i.val)) := by
  fin_cases i
  · exact (congrArg m.read64 (BitVec.add_zero p)).symm
  all_goals rfl

attribute [local irreducible] copyWords afterAdd afterCopy

private theorem copied_field (m : Arm64.Memory) (dst src : Word) :
    readWords (copyWords m dst src 6) dst = readWords m src := by
  apply words_from_read
  intro i
  rw [copied_word m dst src 6 i.val i.isLt (by decide), read_word m src i]

set_option maxHeartbeats 4000000 in
theorem result_words (s : Arm64.State) (b : Boundary s) (p : Added s) (c : CopiedResult s) :
    readCoefficients (afterCopy s).mem (output s) = multiplyNonresidue (readCoefficients s.mem (input s)) := by
  let addr := output s
  have low : readWords (afterCopy s).mem addr = readWords (afterAdd s).mem (temporary s) := by
    rw [c.memory]
    exact copied_field (afterAdd s).mem (output s) (temporary s)
  have fitScratch : (field (temporary s)).Valid := scratch_slice s ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide)
  have fitHigh : (field (addr + 48#64)).Valid :=
    slice_valid (extension addr) 48 48 b.outputs (by change 48+48 ≤ 96; decide) (by decide)
  have scratch : readWords (afterAdd s).mem (temporary s) = difference s := by
    rw [p.memory]
    let stored := writeWords (frameMem s 96#64) (temporary s) (difference s)
    have final := read_written (frameMem s 96#64) (temporary s) (difference s)
    refine Eq.trans (?_ : readWords (writeWords stored (addr + 48#64) (total s)) (temporary s) =
      readWords stored (temporary s)) final
    apply words_agree _ _ fitScratch
    intro p inside
    have outside : ¬(field (addr + 48#64)).Contains p := fun hit =>
      b.stackOutput p
        ⟨slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide) _
          (scratch_slice s |>.symm ▸ inside),
         slice_inside (extension addr) 48 48 b.outputs (by change 48+48 ≤ 96; decide) (by decide) _ hit⟩
    exact writeWords_outside _ _ _ 6 _ (caller_outside_delta _ fitHigh _ outside)
  have high : readWords (afterCopy s).mem (addr + 48#64) = total s := by
    have after : readWords (afterAdd s).mem (addr + 48#64) = total s := by
      rw [p.memory]
      exact read_written _ _ _
    apply Eq.trans _ after
    apply words_agree _ _ fitHigh
    intro p inside
    have away := slices_disjoint (extension addr) 0 48 48 48 b.outputs (by decide)
      (by change 48+48 ≤ 96; decide) (by decide) (by decide)
    have valid : (field addr).Valid := low_slice addr ▸
      slice_valid _ 0 48 b.outputs (by change 0+48 ≤ 96; decide) (by decide)
    rw [c.memory]
    exact copied_outside _ addr _ 6 valid _ (fun hit => away p ⟨(low_slice addr).symm ▸ hit, inside⟩)
  exact congrArg₂ Coefficients.mk (low.trans scratch) high

end Crypto.BlsFp2MulNr.ARM64
