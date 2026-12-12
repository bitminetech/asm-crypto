import Proofs.BlsFp2MulFpStandard.X86Run
import Proofs.BlsFp2MulFpStandard.EthLibAdapter

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulus)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add (Element)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (Event platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem lanes_separate {r : Region} (valid : r.Valid) (length : r.bytes = 96) :
    (lane r true).Disjoint (lane r false) := by
  intro p ⟨hi, lo⟩
  have limit := valid
  unfold Region.Valid at limit
  rw [length] at limit
  have shifted : (r.base + 48#64).toNat = r.base.toNat + 48 := by
    rw [BitVec.toNat_add]
    change (r.base.toNat + 48) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have ge := hi.1
  have lt := lo.2
  change (r.base + 48#64).toNat ≤ p.toNat at ge
  change (r.base + 0#64).toNat + 48 > p.toNat at lt
  rw [BitVec.add_zero] at lt
  omega

theorem child_scratch_slice {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool} {s : Cpu}
    (ready : Ready c hi s) : childScratch s = regionSlice (frame c.cpu) 0 56 := by
  simp [childScratch, ready.stack, frame, regionSlice, BitVec.sub_sub]

theorem child_scratch_in {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool} {s : Cpu}
    (ready : Ready c hi s) {p : Val} (hit : (childScratch s).Contains p) : (frame c.cpu).Contains p := by
  rw [child_scratch_slice ready] at hit
  exact regionSlice_inside _ _ _ c.stackExtent (by change 0 + 56 ≤ 88; decide) p hit

theorem inner_link_in {sha : Bool} {base : Val} (c : Call sha base) {p : Val}
    (hit : (regionSlice (frame c.cpu) 56 8).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackExtent (by change 56 + 8 ≤ 88; decide) p hit

theorem branch_mem {sha : Bool} {base : Val} {hi : Bool} (c : Call sha base) (s : Cpu)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) (p : Val)
    (away : ¬ (regionSlice (frame c.cpu) 56 8).Contains p) :
    (invoked sha base hi s).mem.read p = s.mem.read p := by
  have valid := Crypto.HMACSHA256.regionSlice_valid (frame c.cpu) 56 8 c.stackExtent
    (by change 56 + 8 ≤ 88; decide)
  have slot : s.regs.get .rsp - 8#64 = (regionSlice (frame c.cpu) 56 8).base := by
    rw [sp]
    change _ = c.cpu.regs.get .rsp - 88#64 + 56#64
    bv_omega
  change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base hi)).read p = _
  rw [slot]
  exact store64_outside _ _ _ _ (caller_outside_delta _ valid p away)

theorem child_out_eq {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool} {s : Cpu}
    (ready : Ready c hi s) : childOut s = lane (dst c.cpu) hi := by
  simp [childOut, ready.out, lane, regionSlice]

def resultWords (s : Cpu) (r : Region) : Element :=
  ⟨(memoryWords s (lane r false).base).bytes, (memoryWords s (lane r true).base).bytes⟩

attribute [local irreducible] lowEntry lowDone highEntry highDone

theorem Run.coefficients {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) :
    ((memoryWords (native sha base c.cpu) (lane (dst c.cpu) false).base).value,
      (memoryWords (native sha base c.cpu) (lane (dst c.cpu) true).base).value) =
      ethlibReference (resultWords c.cpu (left c.cpu))
        ((memoryWords c.cpu (right c.cpu).base).bytes) := by
  have preserveLow : memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) false).base =
      memoryWords (lowDone sha base c.cpu) (lane (dst c.cpu) false).base := by
    apply words_same _ _ _ rfl (lane_valid rfl c.dstExtent false)
    intro p hit
    have child := r.highResult.frame p
      (fun match' => c.stackDst p ⟨child_scratch_in r.highReady match', lane_member rfl c.dstExtent hit⟩)
      (fun match' => lanes_separate c.dstExtent rfl p ⟨by rw [child_out_eq r.highReady] at match'; exact match', hit⟩)
    have prepSP : (upperPrep sha base c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 24#64 := by
      change (setUpper (lowDone sha base c.cpu)).regs.get .rsp = _
      simpa (config := {decide := true}) [setUpper, Regs.get_set_ne] using r.lowResult.stack
    have branch := branch_mem (hi := true) c (upperPrep sha base c.cpu) prepSP p (fun overlap =>
      c.stackDst p ⟨inner_link_in c overlap, lane_member rfl c.dstExtent hit⟩)
    have same : (highEntry sha base c.cpu).mem.read p = (lowDone sha base c.cpu).mem.read p := by
      unfold highEntry
      exact branch
    exact child.trans same
  have valid (region : Region) (can : ∀ hi, (memoryWords c.cpu (lane region hi).base).value < modulus) :
      ofLE (resultWords c.cpu region).c0 < modulus ∧
      ofLE (resultWords c.cpu region).c1 < modulus := by
    exact ⟨by rw [resultWords, Crypto.BlsFpNeg.ofLE_words]; exact can false,
      by rw [resultWords, Crypto.BlsFpNeg.ofLE_words]; exact can true⟩
  obtain ⟨a0, a1⟩ := valid _ c.canonicalLeft
  have k : ofLE (memoryWords c.cpu (right c.cpu).base).bytes < modulus := by
    rw [Crypto.BlsFpNeg.ofLE_words]
    exact c.canonicalRight
  rw [ethlib_agreement _ _ a0 a1 k]
  unfold native
  simp only [memoryWords, tail_memory]
  change ((memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) false).base).value,
      (memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) true).base).value) = _
  unfold Crypto.BlsFp2MulFp.reference
  simp only [resultWords, Crypto.BlsFpNeg.ofLE_words]
  exact Prod.ext ((congrArg Crypto.BlsFpNeg.Words.value preserveLow).trans r.lowResult.value) r.highResult.value

end Crypto.BlsFp2MulFpStandard.X86_64
