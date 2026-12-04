import Proofs.BlsFp2MulNr.RISCVComposition
import Proofs.BlsFp2MulNr.RISCVCopy
import Proofs.BlsFp2Add.ARMEqual

namespace Crypto.BlsFp2MulNr.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside
  slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)

abbrev Word := Addr
set_option maxRecDepth 18000

def atCopy (s : CPU) := runDecoded copyStart (afterAdd s)
def afterCopy (s : CPU) := runCopy (atCopy s) 6

private theorem copy_args (u : CPU) :
    let v := runDecoded copyStart u
    source v = u.reg 2#5 ∧ target v = u.reg 9#5 ∧ v.reg 7#5 = 6#64 ∧
    v.mem = u.mem ∧ v.pc = u.pc + 6#64 ∧ v.reg 2#5 = u.reg 2#5 := by
  simp (config := {decide := true}) [copyStart, source, target, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

structure CopyReady (s : CPU) : Prop where
  source : source (atCopy s) = temporary s
  target : target (atCopy s) = output s
  count : (atCopy s).reg 7#5 = 6#64
  memory : (atCopy s).mem = (afterAdd s).mem
  cursor : (atCopy s).pc = s.pc + 64#64
  stack : (atCopy s).reg 2#5 = temporary s

theorem ready_copy (s : CPU) (p : Added s) : CopyReady s := by
  obtain ⟨src, dst, count, m, pc, sp⟩ := copy_args (afterAdd s)
  refine ⟨src.trans p.stack, dst.trans p.savedDst, count, m, ?_, sp.trans p.stack⟩
  unfold atCopy
  rw [pc, p.pc, BitVec.add_assoc]
  rfl

theorem low_slice (addr : Addr) : slice ⟨addr, 96⟩ 0 48 = field addr := by simp [slice, field]

theorem iteration (s : CPU) (b : Boundary s) (p : CopyReady s) (n : Nat) (hn : n ≤ 6) :
    CopyEffect (atCopy s) (runCopy (atCopy s) n) n := by
  have sv : (field (temporary s)).Valid := scratch_eq s ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide)
  have dv : (field (output s)).Valid := low_slice (output s) ▸
    slice_valid _ 0 48 b.resultValid (by change 0+48 ≤ 96; decide) (by decide)
  have disjoint : (field (output s)).Disjoint (field (temporary s)) := by
    rw [← low_slice, ← scratch_eq]
    intro addr both
    exact b.stackResult addr
      ⟨slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide) addr both.2,
       slice_inside _ 0 48 b.resultValid (by change 0+48 ≤ 96; decide) (by decide) addr both.1⟩
  apply copy_prefix_effect _ p.count _ _ _ n hn
  · rw [p.target]; exact dv
  · rw [p.source]; exact sv
  · rw [p.target, p.source]; exact .inr disjoint

structure CopiedResult (s : CPU) : Prop where
  memory : (afterCopy s).mem = copyWords (afterAdd s).mem (output s) (temporary s) 6
  cursor : (afterCopy s).pc = s.pc + 82#64
  stack : (afterCopy s).reg 2#5 = temporary s

theorem copy_effect (s : CPU) (b : Boundary s) (p : CopyReady s) : CopiedResult s := by
  have effect := iteration s b p 6 (by decide)
  refine ⟨?_, ?_, effect.stack.trans p.stack⟩
  · unfold afterCopy
    rw [effect.memory, p.memory, p.target, p.source]
  · unfold afterCopy
    rw [effect.pc, if_pos rfl, p.cursor, BitVec.add_assoc]
    rfl

private theorem read_written (m : Arm64.Memory) (addr : Word) (value : Words) :
    readWords (writeWords m addr value) addr = value := by
  apply words_from_read
  intro i
  exact writeWords_word _ _ (nthWord value) 6 i.val i.isLt (by decide)

private theorem read_word (m : Arm64.Memory) (p : Word) (i : Fin 6) :
    nthWord (readWords m p) i.val = m.read64 (p + BitVec.ofNat 64 (8 * i.val)) := by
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
theorem result_words (s : CPU) (b : Boundary s) (p : Added s) (c : CopiedResult s) :
    readCoefficients (afterCopy s).mem (output s) = multiplyNonresidue (readCoefficients s.mem (input s)) := by
  let addr := output s
  have low : readWords (afterCopy s).mem addr = readWords (afterAdd s).mem (temporary s) := by
    rw [c.memory]
    exact copied_field (afterAdd s).mem (output s) (temporary s)
  have fitScratch : (field (temporary s)).Valid := scratch_eq s ▸
    slice_valid _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide)
  have fitHigh : (field (addr + 48#64)).Valid :=
    slice_valid ((⟨addr, 96⟩ : Region)) 48 48 b.resultValid (by change 48+48 ≤ 96; decide) (by decide)
  have scratch : readWords (afterAdd s).mem (temporary s) = difference s := by
    rw [p.memory]
    let stored := writeWords (frameMemory s) (temporary s) (difference s)
    have final := read_written (frameMemory s) (temporary s) (difference s)
    refine Eq.trans (?_ : readWords (writeWords stored (addr + 48#64) (total s)) (temporary s) =
      readWords stored (temporary s)) final
    apply words_agree _ _ fitScratch
    intro p inside
    have scr : (scratch s).Contains p := (scratch_eq s).symm ▸ inside
    have outside : ¬(field (addr + 48#64)).Contains p := fun hit =>
      b.stackResult p
        ⟨slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 160; decide) (by decide) _
          scr,
         slice_inside ((⟨addr, 96⟩ : Region)) 48 48 b.resultValid (by change 48+48 ≤ 96; decide) (by decide) _ hit⟩
    exact writeWords_outside _ _ _ 6 _ (caller_outside_delta _ fitHigh _ outside)
  have high : readWords (afterCopy s).mem (addr + 48#64) = total s := by
    have after : readWords (afterAdd s).mem (addr + 48#64) = total s := by
      rw [p.memory]
      exact read_written _ _ _
    apply Eq.trans _ after
    apply words_agree _ _ fitHigh
    intro p inside
    have away := slices_disjoint ((⟨addr, 96⟩ : Region)) 0 48 48 48 b.resultValid (by decide)
      (by change 48+48 ≤ 96; decide) (by decide) (by decide)
    have valid : (field addr).Valid := low_slice addr ▸
      slice_valid _ 0 48 b.resultValid (by change 0+48 ≤ 96; decide) (by decide)
    rw [c.memory]
    exact copied_outside _ addr _ 6 valid _ (fun hit => away p ⟨(low_slice addr).symm ▸ hit, inside⟩)
  exact congrArg₂ Coefficients.mk (low.trans scratch) high

end Crypto.BlsFp2MulNr.RISCV64
