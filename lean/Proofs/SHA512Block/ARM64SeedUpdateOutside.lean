import Proofs.SHA512Block.ARM64SeedWrapperBuffer

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] updateSaved updateCopied updateCopyStart updateReturned copySeedBuffer

set_option maxRecDepth 8192 in
theorem seedUpdate_keepsOutside (s : Arm64.State) (place : SeedUpdatePlacement s) (p : Word)
    (save : 96 ≤ (p - (s.sp - 96#64)).toNat)
    (count : 8 ≤ (p - (s.readReg64 .x0 + 64#64)).toNat)
    (buffer : 32 ≤ (p - (s.readReg64 .x0 + 72#64)).toNat) :
    (updateReturned s).mem.cells p = s.mem.cells p := by
  let start := updateCopyStart s
  have frame := seedFrame_enter .update s place.prologue
  have front := updateFront_effect (updateSaved s) place.front
  have tail := updateTail_effect (updateFrontDone s) front.count
  have mem : start.mem = (frameMem s 96#64).write64 (s.readReg64 .x0 + 64#64) 32#64 := by
    have prep : start.mem = (updateFrontDone s).mem := by
      unfold start updateCopyStart updateShortDone
      exact tail.memory
    have written : (updateFrontDone s).mem =
        (updateSaved s).mem.write64 ((updateSaved s).readReg64 .x0 + 64#64) 32#64 := front.memory
    have original : (updateSaved s).mem = frameMem s 96#64 := by unfold updateSaved; exact frame.memory
    have addr : (updateSaved s).readReg64 .x0 = s.readReg64 .x0 := by unfold updateSaved; exact frame.first
    rw [prep, written, original, addr]
  have startKept : start.mem.cells p = s.mem.cells p := by
    rw [mem, write64_cells_outside _ _ _ _ count]
    exact writeWords_outside _ _ _ 12 _ save
  have outside : 32 ≤ (p - start.readReg64 .x11).toNat := by
    rw [show start.readReg64 .x11 = _ from updateCopiedDestination s place]
    exact buffer
  have copied (t : Arm64.State) (access : SeedCopyGrants t)
      (away : 32 ≤ (p - t.readReg64 .x11).toNat) :
      (copySeedBuffer t).mem.cells p = t.mem.cells p :=
    (copySeedBuffer_data t access).2.2 p away
  have kept : (updateCopied s).mem.cells p = start.mem.cells p := by
    unfold updateCopied
    exact copied (updateCopyStart s) place.copy outside
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (updateRestores s place).2).trans
    (kept.trans startKept)

end Crypto.SHA512Block.ARM64
