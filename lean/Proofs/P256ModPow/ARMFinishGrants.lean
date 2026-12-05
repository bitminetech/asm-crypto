import Proofs.P256ModPow.ARMSession

namespace Crypto.P256.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside writeWords_canRead)
open Crypto.P256.ModAdd.ARM64 (writeLimbs WriteBlock)

namespace Invocation

variable {base : Word} (c : Invocation base)

private theorem loopBase : baseRegion (opened c.cpu).sp = regionSlice (stack c.cpu) 0 32 := by
  change (⟨(opened c.cpu).sp, 32⟩ : Region) = ⟨c.cpu.sp - 160#64 + 0#64, 32⟩
  rw [c.open_frame.stack, BitVec.add_zero]

private theorem loopAcc : accRegion (opened c.cpu).sp = regionSlice (stack c.cpu) 32 32 := by
  change (⟨(opened c.cpu).sp + 32#64, 32⟩ : Region) = ⟨c.cpu.sp - 160#64 + 32#64, 32⟩
  rw [c.open_frame.stack]

private theorem acc_inside (p : Word) (inside : (accRegion (opened c.cpu).sp).Contains p) : (stack c.cpu).Contains p := by
  rw [c.loopAcc] at inside
  exact Crypto.HMACSHA256.regionSlice_inside _ 32 32 c.stackValid (by change 64 ≤ 160; decide) p inside

section
attribute [local irreducible] writeLimbs

set_option maxHeartbeats 2200000 in
private theorem initialized_cells (s : Arm64.State) (layout : Layout s.sp (s.readReg64 .x20) (s.readReg64 .x21))
    (p : Word) (awayBase : ¬(baseRegion s.sp).Contains p) (awayAcc : ¬(accRegion s.sp).Contains p) :
    (initialMemory s).cells p = s.mem.cells p := by
  have a : (initialMemory s).cells p = (baseMemory s).cells p :=
    cells_preserved (baseMemory s) (accRegion s.sp) (oneInput s) p
      (by change 32 ≤ 32; exact Nat.le_refl _) layout.accValid awayAcc
  have b : (baseMemory s).cells p = s.mem.cells p :=
    cells_preserved s.mem (baseRegion s.sp) (baseInput s) p
      (by change 32 ≤ 32; exact Nat.le_refl _) layout.baseValid awayBase
  exact a.trans b
end

attribute [local irreducible] opened Invocation.loopStart Invocation.loopEnd

theorem local_frame (p : Word) (awayBase : ¬(baseRegion (opened c.cpu).sp).Contains p)
    (awayAcc : ¬(accRegion (opened c.cpu).sp).Contains p) :
    c.loopEnd.mem.cells p = (opened c.cpu).mem.cells p := by
  have afterInit := c.initialized.initialized
  have still := c.loop_result.stable.memory p (by rwa [afterInit.stack])
  have initial := congrArg (fun m : Arm64.Memory => m.cells p) afterInit.memory
  exact still.trans (initial.trans (initialized_cells _ c.open_layout p awayBase awayAcc))

theorem save_frame (p : Word) (saved : (saveArea c.cpu).Contains p) :
    c.loopEnd.mem.cells p = (frameMem c.cpu 96#64).cells p := by
  have a (hit : (accRegion (opened c.cpu).sp).Contains p) : False := by
    rw [c.loopAcc] at hit
    exact regionSlices_disjoint (stack c.cpu) 32 32 64 96 c.stackValid (by decide)
      (by change 160 ≤ 160; exact Nat.le_refl _) p ⟨hit, saved⟩
  have b (hit : (baseRegion (opened c.cpu).sp).Contains p) : False := by
    rw [c.loopBase] at hit
    exact regionSlices_disjoint (stack c.cpu) 0 32 64 96 c.stackValid (by decide)
      (by change 160 ≤ 160; exact Nat.le_refl _) p ⟨hit, saved⟩
  exact (c.local_frame p b a).trans (congrArg (fun m : Arm64.Memory => m.cells p) c.open_frame.memory)

theorem before_output_frame (p : Word) (outside : ¬(stack c.cpu).Contains p) : c.loopEnd.mem.cells p = c.cpu.mem.cells p := by
  rw [c.local_frame p (fun h => outside (c.localBase_in h)) (fun h => outside (c.acc_inside p h)), c.open_frame.memory]
  have away : ¬(saveArea c.cpu).Contains p := fun h => outside (c.save_inside h)
  have dist := caller_outside_delta _ c.saveValid p away
  rw [frame_base] at dist
  exact writeWords_outside _ _ _ 12 p dist

end Invocation

end Crypto.P256.ModPow.ARM64
