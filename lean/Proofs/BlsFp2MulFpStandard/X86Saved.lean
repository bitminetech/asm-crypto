import Proofs.BlsFp2MulFpStandard.X86Result

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left)
open Crypto.BlsFp2Add.X86_64 (remembered)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot store64_outside)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

def wrapperStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 32#64, 32⟩
def slotOffset (i : Fin 3) : Nat := 24 - 8*i.val
def slotReg (i : Fin 3) : GPR := savedReg ⟨i.val, by omega⟩

theorem entry_memory (s : Cpu) :
    (entered s).mem = (s.mem.writeSize .q ((wrapperStack s).base + 24#64) (s.regs.get .rbx)
      |>.writeSize .q ((wrapperStack s).base + 16#64) (s.regs.get .rbp)
      |>.writeSize .q ((wrapperStack s).base + 8#64) (s.regs.get .r12)) := by
  have first : (wrapperStack s).base + 24#64 = s.regs.get .rsp - 8#64 := by unfold wrapperStack; bv_omega
  have second : (wrapperStack s).base + 16#64 = s.regs.get .rsp - 16#64 := by unfold wrapperStack; bv_omega
  have third : (wrapperStack s).base + 8#64 = s.regs.get .rsp - 24#64 := by unfold wrapperStack; bv_omega
  simp (config := {decide := true}) [entered, spills, remembered, saveRegister, Regs.get_set_same,
    Regs.get_set_ne, BitVec.sub_sub, first, second, third]

private theorem read_other (m : Mem) (b v : Val) (start location : Nat)
    (apart : ∀ j < 8, 8 ≤ (BitVec.ofNat 64 (start + j) - BitVec.ofNat 64 location).toNat) :
    (m.writeSize .q (b + BitVec.ofNat 64 location) v).readSize .q (b + BitVec.ofNat 64 start) =
      m.readSize .q (b + BitVec.ofNat 64 start) := by
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  apply store64_outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
  exact apart j fit

theorem entry_slot (s : Cpu) (i : Fin 3) :
    (entered s).mem.readSize .q ((wrapperStack s).base + BitVec.ofNat 64 (slotOffset i)) =
      s.regs.get (slotReg i) := by
  rw [entry_memory]
  have apart (j : Nat) (fits : j < 8) (loc start : Nat) (bounded : start < 32) (separate : loc+8 ≤ start) :
      8 ≤ (BitVec.ofNat 64 (start+j) - BitVec.ofNat 64 loc).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have h24_8 := fun j h => apart j h 8 24 (by decide) (by decide)
  have h24_16 := fun j h => apart j h 16 24 (by decide) (by decide)
  have h16_8 := fun j h => apart j h 8 16 (by decide) (by decide)
  let m1 := s.mem.writeSize .q ((wrapperStack s).base + 24#64) (s.regs.get .rbx)
  let m2 := m1.writeSize .q ((wrapperStack s).base + 16#64) (s.regs.get .rbp)
  have step24_8 := read_other m2 ((wrapperStack s).base) (s.regs.get .r12) 24 8 h24_8
  have step24_16 := read_other m1 ((wrapperStack s).base) (s.regs.get .rbp) 24 16 h24_16
  have step16_8 := read_other m2 ((wrapperStack s).base) (s.regs.get .r12) 16 8 h16_8
  fin_cases i
  · change _ = s.regs.get .rbx
    refine (step24_8.trans (step24_16.trans ?_))
    exact readSize_writeSize_q _ _ _
  · change _ = s.regs.get .rbp
    refine step16_8.trans ?_
    exact readSize_writeSize_q _ _ _
  · exact readSize_writeSize_q _ _ _

attribute [local irreducible] lowEntry lowDone highDone

theorem Run.savedslot {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) (i : Fin 3) :
    (highDone sha base c.cpu).mem.readSize .q ((wrapperStack c.cpu).base + BitVec.ofNat 64 (slotOffset i)) =
      c.cpu.regs.get (slotReg i) := by
  apply Eq.trans _ (entry_slot _ i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let k := slotOffset i + j
  let p := (wrapperStack c.cpu).base + BitVec.ofNat 64 k
  have ik : i.val < 3 := i.isLt
  have bounds : k < 32 := by dsimp [k, slotOffset]; omega
  have slot : (wrapperStack c.cpu).base = (frame c.cpu).base + 56#64 := by
    simp [wrapperStack, frame]
    bv_omega
  have above : (regionSlice (frame c.cpu) 64 24).Contains p := by
    have he : p = (frame c.cpu).base + BitVec.ofNat 64 (56 + k) := by
      change (wrapperStack c.cpu).base + BitVec.ofNat 64 k = _
      rw [slot, BitVec.add_assoc, ← show BitVec.ofNat 64 56 = 56#64 from rfl, ← BitVec.ofNat_add]
    have lower : 8 ≤ k := by dsimp [k, slotOffset]; omega
    have shape : p = (regionSlice (frame c.cpu) 64 24).base + BitVec.ofNat 64 (k - 8) := by
      rw [he, regionSlice]
      change _ = (frame c.cpu).base + 64#64 + BitVec.ofNat 64 (k - 8)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [shape]
    exact caller_region_contains_offset _ (Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackExtent
      (by change 64 + 24 ≤ 88; decide)) _ (by change k - 8 < 24; omega)
  have frameHit := Crypto.HMACSHA256.regionSlice_inside (frame c.cpu) 64 24 c.stackExtent
    (by change 64 + 24 ≤ 88; decide) p above
  have noLink : ¬(regionSlice (frame c.cpu) 56 8).Contains p :=
    fun hit => regionSlices_disjoint _ 56 8 64 24 c.stackExtent (by decide)
      (by change 64 + 24 ≤ 88; decide) p ⟨hit, above⟩
  have noScratch (sz : Bool) (t : Cpu) (h : Ready c sz t) : ¬(childScratch t).Contains p := by
    rw [child_scratch_slice h]
    exact fun hit => regionSlices_disjoint _ 0 56 64 24 c.stackExtent (by decide)
      (by change 64 + 24 ≤ 88; decide) p ⟨hit, above⟩
  have noOut (sz : Bool) (t : Cpu) (h : Ready c sz t) : ¬(childOut t).Contains p := by
    rw [child_out_eq h]
    exact fun hit => c.stackDst p ⟨frameHit, lane_member rfl c.dstExtent hit⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change (highDone sha base c.cpu).mem.read p = (entered c.cpu).mem.read p
  have high := r.highResult.frame p (noScratch true _ r.highReady) (noOut true _ r.highReady)
  have low := r.lowResult.frame p (noScratch false _ r.lowReady) (noOut false _ r.lowReady)
  have upSP : (upperPrep sha base c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 24#64 := by
    change (setUpper (lowDone sha base c.cpu)).regs.get .rsp = _
    simpa (config := {decide := true}) [setUpper, Regs.get_set_ne] using r.lowResult.stack
  have intro0 := branch_mem (hi := false) c (entered c.cpu) (enter_stack _) p noLink
  have intro1 := branch_mem (hi := true) c (upperPrep sha base c.cpu) upSP p noLink
  have branch0 : (lowEntry sha base c.cpu).mem.read p = (entered c.cpu).mem.read p := by
    unfold lowEntry
    exact intro0
  have branch1 : (highEntry sha base c.cpu).mem.read p = (lowDone sha base c.cpu).mem.read p := by
    unfold highEntry
    exact intro1
  exact high.trans (branch1.trans (low.trans branch0))

end Crypto.BlsFp2MulFpStandard.X86_64
