import Proofs.BlsFp2AddStandard.X86Result

namespace Crypto.BlsFp2AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.ARM64.Imported (caller_region_contains_offset bv_add_sub_add_left)
open Crypto.BlsFp2Add.X86_64 (remembered withArguments)
open Crypto.HMACSHA256.X86_64 (saveRegister restoreSlot store64_outside)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def slotOffset (i : Fin 3) : Nat := 24 - 8*i.val
def slotReg (i : Fin 3) : GPR := savedReg ⟨i.val, by omega⟩

theorem entry_memory (s : Cpu) :
    (entered s).mem = (s.mem.writeSize .q ((frame s).base + 24#64) (s.regs.get .rbx)
      |>.writeSize .q ((frame s).base + 16#64) (s.regs.get .rbp)
      |>.writeSize .q ((frame s).base + 8#64) (s.regs.get .r12)) := by
  have first : (frame s).base + 24#64 = s.regs.get .rsp - 8#64 := by unfold frame; bv_omega
  have second : (frame s).base + 16#64 = s.regs.get .rsp - 16#64 := by unfold frame; bv_omega
  have third : (frame s).base + 8#64 = s.regs.get .rsp - 24#64 := by unfold frame; bv_omega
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
    (entered s).mem.readSize .q ((frame s).base + BitVec.ofNat 64 (slotOffset i)) =
      s.regs.get (slotReg i) := by
  rw [entry_memory]
  have apart (j : Nat) (fits : j < 8) (loc start : Nat) (bounded : start < 32) (separate : loc+8 ≤ start) :
      8 ≤ (BitVec.ofNat 64 (start+j) - BitVec.ofNat 64 loc).toNat := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have h24_8 := fun j h => apart j h 8 24 (by decide) (by decide)
  have h24_16 := fun j h => apart j h 16 24 (by decide) (by decide)
  have h16_8 := fun j h => apart j h 8 16 (by decide) (by decide)
  let m1 := s.mem.writeSize .q ((frame s).base + 24#64) (s.regs.get .rbx)
  let m2 := m1.writeSize .q ((frame s).base + 16#64) (s.regs.get .rbp)
  have step24_8 := read_other m2 ((frame s).base) (s.regs.get .r12) 24 8 h24_8
  have step24_16 := read_other m1 ((frame s).base) (s.regs.get .rbp) 24 16 h24_16
  have step16_8 := read_other m2 ((frame s).base) (s.regs.get .r12) 16 8 h16_8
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
    (highDone sha base c.cpu).mem.readSize .q ((frame c.cpu).base + BitVec.ofNat 64 (slotOffset i)) =
      c.cpu.regs.get (slotReg i) := by
  apply Eq.trans _ (entry_slot _ i)
  apply Mem.readN_congr _ _ _ 8
  intro j fit
  let k := slotOffset i + j
  let p := (frame c.cpu).base + BitVec.ofNat 64 k
  have ik : i.val < 3 := i.isLt
  have bounds : 8 ≤ k ∧ k < 32 := by dsimp [k, slotOffset]; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change (highDone sha base c.cpu).mem.read p = (entered c.cpu).mem.read p
  have frameHit := caller_region_contains_offset _ c.stackExtent k bounds.2
  have noLink : ¬(⟨(frame c.cpu).base, 8⟩ : Region).Contains p := by
    intro near
    have valid := c.stackExtent
    change (frame c.cpu).base.toNat + 32 ≤ 2^64 at valid
    have lt := near.2
    change ((frame c.cpu).base + BitVec.ofNat 64 k).toNat < (frame c.cpu).base.toNat + 8 at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : (frame c.cpu).base.toNat + k < 2^64)] at lt
    omega
  have high := r.highPath.keeps_unwritable p (fun grant =>
    c.stackDst p ⟨frameHit, lane_member rfl c.dstExtent (hi := true) (by simpa only [r.highReady.out] using grant.2)⟩)
  have low := r.lowPath.keeps_unwritable p (fun grant =>
    c.stackDst p ⟨frameHit, lane_member rfl c.dstExtent (hi := false) (by simpa only [r.lowReady.out] using grant.2)⟩)
  have up := (child_return r.lowReady r.lowResult).2
  have upSP : (upperPrep sha base c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 24#64 := by
    change (withArguments true (lowDone sha base c.cpu)).regs.get .rsp = _
    simpa (config := {decide := true}) [withArguments, Regs.get_set_ne] using up
  have intro0 := branch_mem (hi := false) c (entered c.cpu) (enter_stack _) p noLink
  have intro1 := branch_mem (hi := true) c (upperPrep sha base c.cpu) upSP p noLink
  have part0 : (lowEntry sha base c.cpu).mem.read p = (entered c.cpu).mem.read p := by
    unfold lowEntry
    exact intro0
  have part1 : (highEntry sha base c.cpu).mem.read p = (lowDone sha base c.cpu).mem.read p := intro1
  exact high.trans (part1.trans (low.trans part0))

end Crypto.BlsFp2AddStandard.X86_64
