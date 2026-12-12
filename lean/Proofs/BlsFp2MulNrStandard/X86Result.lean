import Proofs.BlsFp2MulNrStandard.X86Run
import Proofs.BlsFp2MulNrStandard.EthLibAdapter

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add (Element)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.BlsFpSub.X86_64.Standard (fieldRegion entryResultAddr entryInputAddr entryRightAddr leftInput rightInput)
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

theorem branch_mem {sha : Bool} {base : Val} {hi : Bool} (c : Call sha base) (s : Cpu)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) (p : Val)
    (away : ¬ (⟨(frame c.cpu).base, 8⟩ : Region).Contains p) :
    (invoked sha base hi s).mem.read p = s.mem.read p := by
  have slot : s.regs.get .rsp - 8#64 = (frame c.cpu).base := by
    rw [sp]; simp [frame, BitVec.sub_sub]
  change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base hi)).read p = _
  rw [slot]
  apply store64_outside
  by_contra! near
  apply away
  have valid := c.stackExtent
  change (frame c.cpu).base.toNat + 32 ≤ 2^64 at valid
  have eq : p = (frame c.cpu).base + (p - (frame c.cpu).base) := by bv_omega
  have fit : (p - (frame c.cpu).base).toNat + (frame c.cpu).base.toNat < 2^64 := by omega
  have loc := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : _ < _)] at loc
  exact ⟨by change (frame c.cpu).base.toNat ≤ p.toNat; omega, by change p.toNat < (frame c.cpu).base.toNat + 8; omega⟩

def resultWords (s : Cpu) (r : Region) : Element :=
  ⟨(memoryWords s (lane r false).base).bytes, (memoryWords s (lane r true).base).bytes⟩

theorem transfer {sha : Bool} {base : Val} {c : Call sha base} {s t : Cpu} (ready : Ready c false s)
      (res : Crypto.BlsFpSub.X86_64.Standard.Result (sub_call ready) t) :
      (memoryWords t (lane (dst c.cpu) false).base).value =
      Crypto.BlsFpSub.ethlibReference
        (memoryWords c.cpu (lane (left c.cpu) false).base).bytes
        (memoryWords c.cpu (lane (left c.cpu) true).base).bytes := by
    have field := res.fieldValue
    change (memoryWords t (entryResultAddr s)).value = Crypto.BlsFpSub.ethlibReference
      (memoryWords s (entryInputAddr s)).bytes (memoryWords s (entryRightAddr s)).bytes at field
    simpa only [ready.out, ready.a, ready.b, ready.valueA, ready.valueB] using field

theorem transfer_high {sha : Bool} {base : Val} {c : Call sha base} {s t : Cpu} (ready : Ready c true s)
      (res : Crypto.BlsFpAdd.X86_64.Standard.Result (add_call ready) t) :
      (memoryWords t (lane (dst c.cpu) true).base).value =
      Crypto.BlsFpAdd.ethlibReference
        (memoryWords c.cpu (lane (left c.cpu) false).base).bytes
        (memoryWords c.cpu (lane (left c.cpu) true).base).bytes := by
    have field := res.fieldValue
    change (memoryWords t (entryResultAddr s)).value = Crypto.BlsFpAdd.ethlibReference
      (memoryWords s (entryInputAddr s)).bytes (memoryWords s (entryRightAddr s)).bytes at field
    rw [ready.out, ready.a, ready.b, ready.valueA, ready.valueB] at field
    exact field

attribute [local irreducible] lowEntry lowDone highEntry highDone

theorem Run.coefficients {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) :
    ((memoryWords (native sha base c.cpu) (lane (dst c.cpu) false).base).value,
      (memoryWords (native sha base c.cpu) (lane (dst c.cpu) true).base).value) =
      ethlibReference (resultWords c.cpu (left c.cpu)) := by
  have preserveLow : memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) false).base =
      memoryWords (lowDone sha base c.cpu) (lane (dst c.cpu) false).base := by
    apply words_same _ _ _ rfl (lane_valid rfl c.dstExtent false)
    intro p hit
    have writable : ∀ permit : (childAuthority c true (highEntry sha base c.cpu)).writable p, False := by
      intro permit
      apply lanes_separate c.dstExtent rfl p
      refine ⟨?_, hit⟩
      have area := permit.2
      rw [r.highReady.out] at area
      exact area
    have child := r.highPath.keeps_unwritable p writable
    have stack := (low_return r.lowReady r.lowResult).2
    have prepSP : (upperPrep sha base c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 24#64 := by
      change (withArguments (lowDone sha base c.cpu)).regs.get .rsp = _
      simpa (config := {decide := true}) [withArguments, Regs.get_set_ne] using stack
    have branch := branch_mem (hi := true) c (upperPrep sha base c.cpu) prepSP p (fun overlap =>
      c.stackDst p ⟨⟨overlap.1, by
        have bound := overlap.2
        change p.toNat < (frame c.cpu).base.toNat + 8 at bound
        change p.toNat < (frame c.cpu).base.toNat + 32
        omega⟩, lane_member rfl c.dstExtent hit⟩)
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
  have headValue := transfer r.lowReady r.lowResult
  have tailValue := transfer_high r.highReady r.highResult
  unfold native
  simp only [memoryWords, tail_memory] at ⊢
  change ((memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) false).base).value,
      (memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) true).base).value) = _
  apply Prod.ext
  · change (memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) false).base).value = _
    rw [preserveLow, headValue, ethlib_agreement _ a0 a1]
    exact Crypto.BlsFpSub.ethlib_agreement _ _ a0 a1
  · change (memoryWords (highDone sha base c.cpu) (lane (dst c.cpu) true).base).value = _
    rw [tailValue, ethlib_agreement _ a0 a1]
    exact Crypto.BlsFpAdd.ethlib_agreement _ _ a0 a1

end Crypto.BlsFp2MulNrStandard.X86_64
