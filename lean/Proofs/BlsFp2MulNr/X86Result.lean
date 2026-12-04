import Proofs.BlsFp2MulNr.X86Composition
import Proofs.BlsFp2MulNr.X86Copy

namespace Crypto.BlsFp2MulNr.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_word copied_outside
  slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFp12Conjugate.X86_64 (src dst Copied)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)

abbrev Word := Val
set_option maxRecDepth 18000

def atCopy (s : Cpu) := execute copyStart (afterAdd s)
def afterCopy (s : Cpu) := execute copy (atCopy s)

private theorem copy_args (u : Cpu) (live : u.ms = none) :
    let v := execute copyStart u
    src v = u.regs.get .rsp ∧ dst v = u.regs.get .rbx ∧
    v.mem = u.mem ∧ v.rip = u.rip + 7#64 ∧ v.regs.get .rsp = u.regs.get .rsp ∧ v.ms = none := by
  simp only [copyStart, execute, List.foldl_cons, List.foldl_nil]
  rw [lea_reg _ .rcx .rsp 0 4 live, lea_reg _ .rdx .rbx 0 3 (by exact live)]
  simp (config := {decide := true}) [src, dst, live, Regs.get_set_ne, BitVec.add_assoc]

structure CopyReady (s : Cpu) : Prop where
  source : src (atCopy s) = temporary s
  target : dst (atCopy s) = output s
  memory : (atCopy s).mem = (afterAdd s).mem
  cursor : (atCopy s).rip = s.rip + 61#64
  stack : (atCopy s).regs.get .rsp = temporary s
  live : (atCopy s).ms = none

theorem ready_copy (s : Cpu) (p : Added s) : CopyReady s := by
  obtain ⟨src, dst, m, pc, sp, live⟩ := copy_args (afterAdd s) p.live
  refine ⟨src.trans p.rsp, dst.trans p.savedDst, m, ?_, sp.trans p.rsp, live⟩
  unfold atCopy
  rw [pc, p.pc, BitVec.add_assoc]
  rfl

theorem iteration (s : Cpu) (b : Boundary s) (p : CopyReady s) (n : Nat) (hn : n ≤ 6) :
    Copied (atCopy s) (execute (List.replicate n Crypto.BlsFp12Conjugate.X86_64.copyWord).flatten (atCopy s)) n := by
  have dv : (field (output s)).Valid := low_slice (output s) ▸
    slice_valid _ 0 48 b.outputValid (by change 0+48 ≤ 96; decide) (by decide)
  have disjoint : (field (output s)).Disjoint (field (temporary s)) := by
    intro addr both
    have held : (slice (whole (output s)) 0 48).Contains addr := (low_slice _).symm ▸ both.1
    exact b.stackOutput addr ⟨scratch_inside s b addr both.2,
      slice_inside (whole (output s)) 0 48 b.outputValid (by change 0+48 ≤ 96; decide) (by decide) addr held⟩
  apply copy_prefix _ p.live _ _ _ n hn
  · rw [p.target]; exact dv
  · rw [p.source]; exact scratch_valid s b
  · rw [p.target, p.source]; exact .inr disjoint

structure CopiedResult (s : Cpu) : Prop where
  memory : byteView (afterCopy s).mem = copyWords (byteView (afterAdd s).mem) (output s) (temporary s) 6
  cursor : (afterCopy s).rip = s.rip + 145#64
  stack : (afterCopy s).regs.get .rsp = temporary s
  live : (afterCopy s).ms = none

theorem copy_effect (s : Cpu) (b : Boundary s) (p : CopyReady s) : CopiedResult s := by
  have effect : Copied (atCopy s) (afterCopy s) 6 := iteration s b p 6 (by decide)
  refine ⟨?_, ?_, effect.stack.trans p.stack, effect.live⟩
  · rw [effect.memory, p.memory, p.target, p.source]
  · rw [effect.pc, p.cursor, BitVec.add_assoc]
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
theorem result_words (s : Cpu) (b : Boundary s) (p : Added s) (c : CopiedResult s) :
    readCoefficients (byteView (afterCopy s).mem) (output s) = multiplyNonresidue (readCoefficients (byteView s.mem) (input s)) := by
  let addr := output s
  have low : readWords (byteView (afterCopy s).mem) addr = readWords (byteView (afterAdd s).mem) (temporary s) := by
    rw [c.memory]
    exact copied_field (byteView (afterAdd s).mem) (output s) (temporary s)
  have fitScratch : (field (temporary s)).Valid := scratch_eq s ▸
    slice_valid _ 8 48 b.stackValid (by change 8+48 ≤ 112; decide) (by decide)
  have fitHigh : (field (addr + 48#64)).Valid :=
    slice_valid ((⟨addr, 96⟩ : Region)) 48 48 b.outputValid (by change 48+48 ≤ 96; decide) (by decide)
  have scratch : readWords (byteView (afterAdd s).mem) (temporary s) = difference s := by
    rw [p.memory]
    have clean : readWords (afterSum s) (temporary s) = readWords (beforeSum s) (temporary s) := by
      unfold afterSum
      apply Eq.trans (b := readWords (writeWords (beforeSum s) (output s + 48#64) (partialSum s)) (temporary s))
      · apply words_agree _ _ fitScratch
        intro addr held
        have noHigh : ¬(field (output s + 48#64)).Contains addr := fun hit =>
          b.stackOutput addr ⟨scratch_inside s b addr held, slice_inside (whole (output s)) 48 48 b.outputValid
            (by change 48+48 ≤ 96; decide) (by decide) addr hit⟩
        exact writeWords_outside _ _ _ 6 addr (caller_outside_delta _ fitHigh _ noHigh)
      · apply words_agree _ _ fitScratch
        intro addr held
        have noHigh : ¬(field (output s + 48#64)).Contains addr := fun hit =>
          b.stackOutput addr ⟨scratch_inside s b addr held, slice_inside (whole (output s)) 48 48 b.outputValid
            (by change 48+48 ≤ 96; decide) (by decide) addr hit⟩
        exact writeWords_outside _ _ _ 6 addr (caller_outside_delta _ fitHigh _ noHigh)
    apply clean.trans
    unfold beforeSum
    apply Eq.trans (b := readWords (afterDifference s) (temporary s))
    · apply words_agree _ _ fitScratch
      intro addr held
      have apart := slices_disjoint (stack s) 0 8 8 48 b.stackValid (by decide)
        (by change 8+48 ≤ 112; decide) (by decide) (by decide)
      have sh : (scratch s).Contains addr := (scratch_eq s).symm ▸ held
      exact write64_cells_outside _ _ _ _ (caller_outside_delta _ (nested_valid s b) addr
        (fun h => apart addr ⟨h, sh⟩))
    · exact read_written _ _ _
  have high : readWords (byteView (afterCopy s).mem) (addr + 48#64) = total s := by
    have after : readWords (byteView (afterAdd s).mem) (addr + 48#64) = total s := by
      rw [p.memory]
      unfold afterSum
      exact read_written _ _ _
    apply Eq.trans _ after
    apply words_agree _ _ fitHigh
    intro p inside
    have away := slices_disjoint ((⟨addr, 96⟩ : Region)) 0 48 48 48 b.outputValid (by decide)
      (by change 48+48 ≤ 96; decide) (by decide) (by decide)
    have valid : (field addr).Valid := low_slice addr ▸
      slice_valid _ 0 48 b.outputValid (by change 0+48 ≤ 96; decide) (by decide)
    rw [c.memory]
    exact copied_outside _ addr _ 6 valid _ (fun hit => away p ⟨(low_slice addr).symm ▸ hit, inside⟩)
  exact congrArg₂ Coefficients.mk (low.trans scratch) high

end Crypto.BlsFp2MulNr.X86_64
