import Proofs.BlsFp6MulV.ARMBoundary

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside)

set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
attribute [local irreducible] childEntry arguments

abbrev childBoundary (s : Arm64.State) := Crypto.BlsFp2MulNr.ARM64.Boundary (childEntry s)

private theorem child_sp (s : Arm64.State) (p : Prepared s (arguments s)) :
    (childEntry s).sp - 96#64 = (stack s).base + 48#64 := by
  rw [(placed_child s p).2.2.2.1]
  simp only [temporary, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -192#64 + -96#64 = -288#64 by decide, show -336#64 + 48#64 = -288#64 by decide]

private theorem child_tmp (s : Arm64.State) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.ARM64.temporary (childEntry s) = (stack s).base := by
  unfold Crypto.BlsFp2MulNr.ARM64.temporary
  rw [(placed_child s p).2.2.2.1]
  simp [temporary, stack, BitVec.sub_sub]

theorem child_inputs (s : Arm64.State) (b : Boundary s) (p : Prepared s (arguments s)) :
    Crypto.BlsFp2MulNr.ARM64.readCoefficients (childEntry s).mem
      (Crypto.BlsFp2MulNr.ARM64.input (childEntry s)) = (readFp6 s.mem (input s)).c2 := by
  have placed := placed_child s p
  change readFp2 (childEntry s).mem (input (childEntry s)) = readFp2 s.mem (input s + 192#64)
  rw [placed.2.2.1, placed.2.2.2.2.1]
  have fit : (fp2Region (input s + 192#64)).Valid :=
    slice_valid (fullRegion (input s)) 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide)
  apply fp2_bytes_agree _ _ fit
  intro addr hit
  apply frame_outside s b addr
  exact fun h => b.stackInput addr ⟨frame_inside s b addr h,
    slice_inside _ 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide) _ hit⟩

theorem child_permissions (s : Arm64.State) (b : Boundary s) (p : Prepared s (arguments s)) :
    childBoundary s ∧ Crypto.BlsFp2MulNr.ARM64.CopyAccess (childEntry s) ∧
    Crypto.BlsFp2MulNr.ARM64.ReturnAccess (childEntry s) ∧ (childEntry s).spAligned = true ∧
    (∀ i : Fin 12, (childEntry s).mem.canWrite ((childEntry s).sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) := by
  have entry := placed_child s p
  have childInput : Crypto.BlsFp2MulNr.ARM64.extension (Crypto.BlsFp2MulNr.ARM64.input (childEntry s)) =
      slice (fullRegion (input s)) 192 96 := by
    change fp2Region (input (childEntry s)) = _
    rw [entry.2.2.2.2.1]; rfl
  have childOutput : Crypto.BlsFp2MulNr.ARM64.extension (Crypto.BlsFp2MulNr.ARM64.output (childEntry s)) =
      localResult s := by
    change fp2Region (output (childEntry s)) = _
    rw [entry.2.2.2.2.2.1, local_region]
  have childStack := inner_region s p
  have childPool : Crypto.BlsFp2MulNr.ARM64.field (Crypto.BlsFp2MulNr.ARM64.pool (childEntry s).pc) =
      pool s := by
    rw [entry.1]; rfl
  have outputBase := entry.2.2.2.2.2.1
  have inputBase := entry.2.2.2.2.1
  have frameMemory := entry.2.2.1
  have canRead (addr : Word) (h : s.mem.canRead addr 8 = true) :
      (childEntry s).mem.canRead addr 8 = true := by
    rw [frameMemory]; exact writeWords_canRead _ _ _ _ _ _ h
  have canWrite (addr : Word) (h : s.mem.canWrite addr 8 = true) :
      (childEntry s).mem.canWrite addr 8 = true := by
    rw [frameMemory, frameMem, writeWords_canWrite]; exact h
  have baseEq : (stack s).base + 144#64 = temporary s := local_base s
  have ofs48 : (stack s).base + 192#64 = temporary s + 48#64 := by
    rw [← baseEq, BitVec.add_assoc]; rfl
  have outsidePool : readWords (frameMem s 96#64) (pool s).base = readWords s.mem (pool s).base := by
    apply words_agree _ _ b.poolValid
    intro addr hit
    exact frame_outside s b addr (fun h => b.stackPool addr ⟨frame_inside s b addr h, hit⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [childInput]
    exact slice_valid _ 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide)
  · rw [childOutput]
    exact slice_valid _ 144 96 b.stackValid (by change 144+96 ≤ 336; decide) (by decide)
  · rw [childStack]
    exact slice_valid _ 0 144 b.stackValid (by change 0+144 ≤ 336; decide) (by decide)
  · rw [childPool]; exact b.poolValid
  · rw [childStack, childInput]
    exact fun addr h => b.stackInput addr ⟨inner_inside s b addr h.1,
      slice_inside _ 192 96 b.inputValid (by change 192+96 ≤ 288; decide) (by decide) _ h.2⟩
  · rw [childStack, childOutput]
    exact slices_disjoint (stack s) 0 144 144 96 b.stackValid (by decide)
      (by change 144+96 ≤ 336; decide) (by decide) (by decide)
  · rw [childStack, childPool]
    exact fun addr h => b.stackPool addr ⟨inner_inside s b addr h.1, h.2⟩
  · rw [childOutput, childPool, local_region]
    exact fun addr h => b.stackPool addr ⟨local_inside s b addr h.1, h.2⟩
  · intro i
    change (childEntry s).mem.canRead (input (childEntry s) + BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [inputBase]; apply canRead
    exact window_r b.readInput 192 _ (by have := i.isLt; change 192 + i.val*8 + 8 ≤ 288; omega)
  · intro i
    change (childEntry s).mem.canRead (input (childEntry s) + 48#64 + BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [inputBase, BitVec.add_assoc (input s) 192#64 48#64, show 192#64 + 48#64 = 240#64 by decide]; apply canRead
    exact window_r b.readInput 240 _ (by have := i.isLt; change 240 + i.val*8 + 8 ≤ 288; omega)
  · intro i
    have addr := congrArg Region.base childPool
    change (childEntry s).mem.canRead (Crypto.BlsFp2MulNr.ARM64.pool (childEntry s).pc + BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [show Crypto.BlsFp2MulNr.ARM64.pool (childEntry s).pc = (pool s).base from addr]
    apply canRead
    exact b.readPool _ (by have := i.isLt; change i.val*8 + 8 ≤ 48; omega)
  · intro i
    rw [child_tmp s p]; apply canWrite
    exact b.writeStack _ (by have := i.isLt; change i.val*8 + 8 ≤ 336; omega)
  · intro i
    change (childEntry s).mem.canWrite (output (childEntry s) + 48#64 + BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [outputBase, ← ofs48]; apply canWrite
    exact window_w b.writeStack 192 _ (by have := i.isLt; change 192 + i.val*8 + 8 ≤ 336; omega)
  · rw [child_inputs s b p]
    exact b.canonical.2.2
  · have addr := congrArg Region.base childPool
    rw [frameMemory, show Crypto.BlsFp2MulNr.ARM64.pool (childEntry s).pc = (pool s).base from addr, outsidePool]
    exact b.poolWords
  · intro i
    rw [child_tmp s p]; apply canRead
    exact b.readStack _ (by have := i.isLt; change i.val*8 + 8 ≤ 336; omega)
  · intro i
    change (childEntry s).mem.canWrite (output (childEntry s) + BitVec.ofNat 64 (i.val*8)) 8 = true
    rw [outputBase, ← baseEq]; apply canWrite
    exact window_w b.writeStack 144 _ (by have := i.isLt; change 144 + i.val*8 + 8 ≤ 336; omega)
  · exact entry.2.2.2.2.2.2.trans b.status
  · have aligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp b.stackAligned
    rw [entry.2.2.2.1, temporary]
    apply beq_iff_eq.mpr
    have h := alignment_add s.sp (-288#64) aligned (by decide)
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -192#64 + -96#64 = -288#64 by decide] using h
  · intro i
    rw [child_sp s p]; apply canRead
    exact window_r b.readStack 48 _ (by have := i.isLt; change 48 + 8*i.val + 8 ≤ 336; omega)
  · have aligned : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp b.stackAligned
    change ((childEntry s).sp &&& 15#64 == 0#64) = true
    rw [entry.2.2.2.1, temporary]
    apply beq_iff_eq.mpr
    have h := alignment_add s.sp (-192#64) aligned (by decide)
    simpa only [BitVec.sub_eq_add_neg] using h
  · intro i
    rw [child_sp s p]; apply canWrite
    exact window_w b.writeStack 48 _ (by have := i.isLt; change 48 + 8*i.val + 8 ≤ 336; omega)

end Crypto.BlsFp6MulV.ARM64
