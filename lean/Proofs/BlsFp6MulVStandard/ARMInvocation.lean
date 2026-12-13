import Proofs.BlsFp6MulVStandard.ARMBoundary
import Proofs.BlsFp2MulNrStandard.ARMAmbient

namespace Crypto.BlsFp6MulVStandard.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Crypto.BlsFp6Neg (fullRegion fp2Region readFp2 readFp6 fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (Word slice slice_valid slice_inside slices_disjoint words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp2MulNrStandard.ARM64
  (Call left right dst lane wrapper scalar wrapperRegion scalarRegion lane_aligned)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
attribute [local irreducible] childEntry arguments

structure Invocation (s : Arm64.State) where
  boundary : Boundary s
  stackNoWrap : 240 ≤ s.sp.toNat
  codeAligned : s.pc.toNat % 4 = 0
  inputAligned : (input s).toNat % 8 = 0
  outputAligned : (output s).toNat % 8 = 0
  poolAligned : ∀ hi, (pool s hi).base.toNat % 8 = 0
  childLoaded : (wrapper (fp2Base s)).CodeLoaded s.mem
  scalarLoaded : ∀ hi, (scalar (fp2Base s) hi).CodeLoaded s.mem
  childExtent : (wrapperRegion (fp2Base s)).Valid
  scalarExtent : ∀ hi, (scalarRegion (fp2Base s) hi).Valid
  stackWrapper : (stack s).Disjoint (wrapperRegion (fp2Base s))
  stackScalar : ∀ hi, (stack s).Disjoint (scalarRegion (fp2Base s) hi)
  readInput : ∀ p, (fullRegion (input s)).Contains p → s.mem.canRead p 1 = true
  readPool : ∀ hi p, (pool s hi).Contains p → s.mem.canRead p 1 = true
  readFrame : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  writeFrame : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true

theorem input_words (s : Arm64.State) (b : Boundary s) (p : Prepared s (arguments s)) :
    readFp2 (childEntry s).mem (input (childEntry s)) = (readFp6 s.mem (input s)).c2 := by
  have placed := placed_child s p
  change readFp2 (childEntry s).mem (input (childEntry s)) = readFp2 s.mem (input s + 192#64)
  rw [placed.2.2.1, placed.2.2.2.2.1]
  have fit : (fp2Region (input s + 192#64)).Valid :=
    slice_valid (fullRegion (input s)) 192 96 b.inputValid (by change 192 + 96 ≤ 288; decide) (by decide)
  apply fp2_bytes_agree _ _ fit
  intro addr hit
  apply frame_outside s b addr
  exact fun h => b.stackInput addr ⟨frame_inside s b addr h,
    slice_inside _ 192 96 b.inputValid (by change 192 + 96 ≤ 288; decide) (by decide) _ hit⟩

private def childInvocationAt (s t : Arm64.State) (c : Invocation s)
    (e : t.pc = fp2Base s ∧ t.readReg64 .lr = s.pc + 52#64 ∧
      t.mem = frameMem s 96#64 ∧ t.sp = temporary s ∧
      input t = input s + 192#64 ∧ output t = temporary s ∧ t.status = s.status)
    (inputValue : readFp2 t.mem (input t) = (readFp6 s.mem (input s)).c2) :
    Call (fp2Base s) := by
  let b := c.boundary
  let a := slice (fullRegion (input s)) 192 96
  have src : left t = a := by
    change fp2Region (input t) = _
    rw [e.2.2.2.2.1]
    rfl
  have out : dst t = localResult s := by
    change fp2Region (output t) = _
    rw [e.2.2.2.2.2.1, local_region]
  have work : Crypto.BlsFp2MulNrStandard.ARM64.frame t = innerStack s := by
    unfold Crypto.BlsFp2MulNrStandard.ARM64.frame innerStack slice
    rw [e.2.2.2.1]
    simp [temporary, stack, BitVec.sub_sub]
  have aBound : a.Valid := slice_valid _ 192 96 b.inputValid (by change 192 + 96 ≤ 288; decide) (by decide)
  have tBound : (localResult s).Valid := slice_valid _ 48 96 b.stackValid (by change 48 + 96 ≤ 240; decide) (by decide)
  have wBound : (innerStack s).Valid := slice_valid _ 0 48 b.stackValid (by change 0 + 48 ≤ 240; decide) (by decide)
  have aIn (q : Word) : a.Contains q → (fullRegion (input s)).Contains q :=
    slice_inside _ 192 96 b.inputValid (by change 192 + 96 ≤ 288; decide) (by decide) q
  have tIn (q : Word) : (localResult s).Contains q → (stack s).Contains q :=
    slice_inside _ 48 96 b.stackValid (by change 48 + 96 ≤ 240; decide) (by decide) q
  have wIn := inner_inside s b
  have sep : (innerStack s).Disjoint (localResult s) :=
    slices_disjoint _ 0 48 48 96 b.stackValid (by decide) (by change 48 + 96 ≤ 240; decide) (by decide) (by decide)
  have codeMod (off : Word) (h : off.toNat % 4 = 0) :
      (s.pc + off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64),
      Nat.add_mod, c.codeAligned, h]
  have dataMod (v off : Word) (hv : v.toNat % 8 = 0) (ho : off.toNat % 8 = 0) :
      (v + off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, hv, ho]
  have noWrap : (temporary s).toNat = s.sp.toNat - 192 := by
    unfold temporary
    have h : (192#64) ≤ s.sp := by
      apply BitVec.le_def.mpr
      change 192 ≤ s.sp.toNat
      exact Nat.le_trans (by decide) c.stackNoWrap
    rw [BitVec.toNat_sub_of_le h]
    rfl
  have align16 : (temporary s) &&& 15#64 = 0#64 := by
    simpa only [temporary, BitVec.sub_eq_add_neg] using
      alignment_add s.sp (-192#64) (beq_iff_eq.mp b.stackAligned) (by decide)
  have alignedTemp : (temporary s).toNat % 8 = 0 := by
    have low := congrArg BitVec.toNat align16
    rw [BitVec.toNat_and] at low
    have mask : (15#64).toNat = 2 ^ 4 - 1 := by decide
    rw [mask, Nat.and_two_pow_sub_one_eq_mod _ 4] at low
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), low]
    rfl
  have inputCanonical (hi : Bool) :
      (readWords t.mem (lane (left t) hi).base).value < Crypto.BlsFpNeg.modulus := by
    have h := inputValue
    cases hi
    ·
      have atBase : (lane (left t) false).base = input t := by
        simp [lane, Crypto.BlsFp2MulNrStandard.ARM64.offset, Crypto.HMACSHA256.regionSlice, left, input]
      rw [atBase]
      change (readFp2 t.mem (input t)).c0.value < _
      rw [h]
      exact b.canonical.2.2.1
    · change (readFp2 t.mem (input t)).c1.value < _
      rw [h]
      exact b.canonical.2.2.2
  have keeps (addr : Word) (away : ¬ (stack s).Contains addr) :
      t.mem.cells addr = s.mem.cells addr := by
    rw [e.2.2.1]
    exact frame_outside s b addr (fun h => away (frame_inside s b _ h))
  have codeKeeps {r : Region} {prog : Arm64.Program}
      (valid : r.Valid) (base : prog.base = r.base) (size : prog.code.length = r.bytes)
      (apart : (stack s).Disjoint r) (loaded : prog.CodeLoaded s.mem) : prog.CodeLoaded t.mem := by
    obtain ⟨aligned, fits, contents⟩ := codeLoaded_iff.mp loaded
    apply codeLoaded_iff.mpr
    refine ⟨aligned, fits, ?_⟩
    intro i small
    let address := prog.base + BitVec.ofNat 64 i
    have h := Crypto.ARM64.Imported.caller_region_contains_offset r valid i (size ▸ small)
    have member : r.Contains address := by simpa only [address, base] using h
    have cells := keeps address (fun h' => apart _ ⟨h', member⟩)
    obtain ⟨byte, perm, lazy⟩ := contents i small
    change t.mem.cells (prog.base + BitVec.ofNat 64 i) =
      s.mem.cells (prog.base + BitVec.ofNat 64 i) at cells
    refine ⟨?_, ?_, ?_⟩
    · unfold Arm64.Memory.read8 at *
      rwa [cells]
    · unfold Arm64.Memory.perm at *
      rwa [cells]
    · unfold Arm64.Memory.isLazyFree at *
      rwa [cells]
  have read1 (q : Word) (h : s.mem.canRead q 1 = true) : t.mem.canRead q 1 = true := by
    rw [e.2.2.1]
    exact writeWords_canRead _ _ _ _ _ _ h
  have write1 (q : Word) (h : s.mem.canWrite q 1 = true) : t.mem.canWrite q 1 = true := by
    rw [e.2.2.1, frameMem, writeWords_canWrite]
    exact h
  refine {
    cpu := t, pc := e.1, live := e.2.2.2.2.2.2.trans b.status,
    wrapperLoaded := codeKeeps c.childExtent rfl rfl c.stackWrapper c.childLoaded,
    scalarLoaded := ?_, alignedCode := codeMod _ (by decide), alignedReturn := ?_,
    alignedSP := ?_, alignedLeft := ?_, alignedRight := ?_, alignedOut := ?_, alignedPool := c.poolAligned,
    wrapperExtent := c.childExtent, scalarExtent := c.scalarExtent, stackExtent := work.symm ▸ wBound,
    stackNoWrap := ?_, leftExtent := src.symm ▸ aBound, rightExtent := by change (left t).Valid; rw [src]; exact aBound,
    dstExtent := out.symm ▸ tBound, poolExtent := b.poolValid,
    outputLeft := ?_, outputRight := ?_, outputWrapper := ?_, outputScalar := ?_, outputPool := ?_,
    stackLeft := ?_, stackRight := ?_, stackDst := ?_, stackWrapper := ?_, stackScalar := ?_, stackPool := ?_,
    readLeft := ?_, readRight := ?_, readPool := ?_, readFrame := ?_, writeFrame := ?_, writeOut := ?_,
    modulusMatches := ?_, canonicalLeft := inputCanonical, canonicalRight := inputCanonical }
  · intro hi
    cases hi
    · exact codeKeeps (c.scalarExtent false) rfl rfl (c.stackScalar false) (c.scalarLoaded false)
    · exact codeKeeps (c.scalarExtent true) rfl rfl (c.stackScalar true) (c.scalarLoaded true)
  · rw [e.2.1]
    exact codeMod _ (by decide)
  · unfold Arm64.State.spAligned
    rw [e.2.2.2.1]
    exact beq_iff_eq.mpr align16
  · change (input t).toNat % 8 = 0
    rw [e.2.2.2.2.1]
    exact dataMod _ _ c.inputAligned (by decide)
  · change (input t).toNat % 8 = 0
    rw [e.2.2.2.2.1]
    exact dataMod _ _ c.inputAligned (by decide)
  · change (output t).toNat % 8 = 0
    rw [e.2.2.2.2.2.1]
    exact alignedTemp
  · rw [e.2.2.2.1, noWrap]
    exact Nat.le_sub_of_add_le c.stackNoWrap
  · rw [out, src]
    exact fun q h => b.stackInput q ⟨tIn q h.1, aIn q h.2⟩
  · change (dst t).Disjoint (left t)
    rw [out, src]
    exact fun q h => b.stackInput q ⟨tIn q h.1, aIn q h.2⟩
  · rw [out]
    exact fun q h => c.stackWrapper q ⟨tIn q h.1, h.2⟩
  · intro hi
    rw [out]
    exact fun q h => c.stackScalar hi q ⟨tIn q h.1, h.2⟩
  · intro hi
    rw [out]
    exact fun q h => b.stackPool hi q ⟨tIn q h.1, h.2⟩
  · rw [work, src]
    exact fun q h => b.stackInput q ⟨wIn q h.1, aIn q h.2⟩
  · change (Crypto.BlsFp2MulNrStandard.ARM64.frame t).Disjoint (left t)
    rw [work, src]
    exact fun q h => b.stackInput q ⟨wIn q h.1, aIn q h.2⟩
  · exact work.symm ▸ out.symm ▸ sep
  · rw [work]
    exact fun q h => c.stackWrapper q ⟨wIn q h.1, h.2⟩
  · intro hi
    rw [work]
    exact fun q h => c.stackScalar hi q ⟨wIn q h.1, h.2⟩
  · intro hi
    rw [work]
    exact fun q h => b.stackPool hi q ⟨wIn q h.1, h.2⟩
  · rw [src]
    exact fun q h => read1 q (c.readInput q (aIn q h))
  · change ∀ q, (left t).Contains q → t.mem.canRead q 1 = true
    rw [src]
    exact fun q h => read1 q (c.readInput q (aIn q h))
  · exact fun hi q h => read1 q (c.readPool hi q h)
  · rw [work]
    exact fun q h => read1 q (c.readFrame q (wIn q h))
  · rw [work]
    exact fun q h => write1 q (c.writeFrame q (wIn q h))
  · rw [out]
    exact fun q h => write1 q (c.writeFrame q (tIn q h))
  · intro hi
    apply Eq.trans (b := readWords s.mem (pool s hi).base) _ (b.poolWords hi)
    have width : Region.mk (pool s hi).base 48 = pool s hi := by cases hi <;> rfl
    apply words_agree _ _ (width.symm ▸ b.poolValid hi)
    exact fun q h => keeps q (fun h' => b.stackPool hi q ⟨h', width ▸ h⟩)

def childInvocation (s : Arm64.State) (c : Invocation s) : Call (fp2Base s) :=
  let p := prepared_boundary s c.boundary
  childInvocationAt s (childEntry s) c (placed_child s p) (input_words s c.boundary p)

end Crypto.BlsFp6MulVStandard.ARM64
