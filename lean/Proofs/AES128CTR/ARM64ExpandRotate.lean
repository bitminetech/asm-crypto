import Proofs.AES128CTR.ARM64ScheduleLoop
import Proofs.AES128CTR.ARM64SubWordFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded read32_write32 write32_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_canWrite writeWords_outside)

def rotateSubWordClear (s : Arm64.State) : Arm64.State :=
  runDecoded clearSubWordCode (runDecoded [expansionRotate] s)

def rotateSubWordEntry (s : Arm64.State) : Arm64.State := runDecoded [storeSubWord] (rotateSubWordClear s)

structure RotateWordAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  clear : ∀ i : Fin 8, s.mem.canWrite (subWordBuffer s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  store : s.mem.canWrite (subWordBuffer s) 4 = true

private theorem rotate_keeps_cursor (s : Arm64.State) (r : BitVec 5) (kept : expansionCursor r.toNat = true) :
    (runDecoded [expansionRotate] s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have bound : 20 ≤ r.toNat ∧ r.toNat ≤ 22 := of_decide_eq_true kept
  have notDestination : r ≠ 23#5 := by
    intro eq
    subst r
    exact (by decide : ¬(20 ≤ (23#5).toNat ∧ (23#5).toNat ≤ 22)) bound
  have notZero : r ≠ 31#5 := by
    intro eq
    subst r
    exact (by decide : ¬(20 ≤ (31#5).toNat ∧ (31#5).toNat ≤ 22)) bound
  simp [expansionRotate, runDecoded, Arm64.execInstWithSvc, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, notDestination, notZero]

set_option maxRecDepth 4096 in
theorem rotate_subword_entry_effect (s : Arm64.State) (access : RotateWordAccess s) :
    let out := rotateSubWordEntry s
    out.mem.read32 (subWordBuffer s) = (s.readReg32 .x23).rotateRight 8 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 24#64 ∧
      (∀ r : BitVec 5, expansionCursor r.toNat = true → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ p, 64 ≤ (p - subWordBuffer s).toNat → out.mem.cells p = s.mem.cells p) := by
  let rotated := runDecoded [expansionRotate] s
  let cleared := rotateSubWordClear s
  obtain ⟨rotatedWord, rotatedMem, rotatedSP, rotatedLive, rotatedPC⟩ := expansion_rotate_effect s
  have rotateBuffer : subWordBuffer rotated = subWordBuffer s := congrArg (· + 176#64) rotatedSP
  have aligned : rotated.spAligned = true := by
    change rotated.sp = s.sp at rotatedSP
    simpa only [Arm64.State.spAligned, rotatedSP] using access.aligned
  have writable (i : Fin 8) : rotated.mem.canWrite (subWordBuffer rotated + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change rotated.mem = s.mem at rotatedMem
    rw [rotatedMem, rotateBuffer]
    exact access.clear i
  obtain ⟨clearMem, clearSP, clearLive, clearPC, clearRegs⟩ := clear_subword_effect rotated aligned writable
  have clearBuffer : subWordBuffer cleared = subWordBuffer s := congrArg (· + 176#64) (clearSP.trans rotatedSP)
  have aligned' : cleared.spAligned = true := by
    have same : cleared.sp = s.sp := clearSP.trans rotatedSP
    simpa only [Arm64.State.spAligned, same] using access.aligned
  have write : cleared.mem.canWrite (subWordBuffer cleared) 4 = true := by
    change cleared.mem = _ at clearMem
    change rotated.mem = s.mem at rotatedMem
    rw [clearMem, writeWords_canWrite, rotatedMem, clearBuffer]
    exact access.store
  obtain ⟨mem, sp, status, pc, storedRegs⟩ := store_subword_effect cleared aligned' write
  refine ⟨?_, sp.trans (clearSP.trans rotatedSP), status.trans (clearLive.trans rotatedLive), ?_, ?_, ?_⟩
  · change (runDecoded [storeSubWord] cleared).mem.read32 (subWordBuffer s) = _
    rw [mem, clearBuffer, read32_write32]
    change cleared.regs = rotated.regs at clearRegs
    have kept : cleared.readReg32 .x23 = rotated.readReg32 .x23 := by
      simp only [Arm64.State.readReg32, Arm64.State.readReg64, clearRegs]
    exact kept.trans rotatedWord
  · change (runDecoded [storeSubWord] cleared).pc = _
    change cleared.pc = _ at clearPC
    change rotated.pc = _ at rotatedPC
    rw [pc, clearPC, rotatedPC]
    simp [BitVec.add_assoc]
  · intro r kept
    change (rotateSubWordEntry s).regs = cleared.regs at storedRegs
    change cleared.regs = rotated.regs at clearRegs
    have read : (rotateSubWordEntry s).readReg64 (.gpr r) = rotated.readReg64 (.gpr r) := by
      simp only [Arm64.State.readReg64, storedRegs, clearRegs]
    exact read.trans (rotate_keeps_cursor s r kept)
  · intro p outside
    change (runDecoded [storeSubWord] cleared).mem.cells p = _
    change cleared.mem = _ at clearMem
    change rotated.mem = s.mem at rotatedMem
    rw [mem, clearBuffer, clearMem, rotateBuffer, rotatedMem]
    exact (write32_cells_outside _ _ _ _ (by omega : 4 ≤ (p - subWordBuffer s).toNat)).trans
      (writeWords_outside _ _ _ _ _ outside)

def rotateSubWord (s : Arm64.State) : Arm64.State := executeSubWord (rotateSubWordEntry s)

private theorem subword_low32 (s : Arm64.State) (p : BitVec 64) :
    (subWordPlanes s p 0).setWidth 32 = s.mem.read32 p := by
  change (s.mem.read64 (p + 0#64)).setWidth 32 = _
  rw [BitVec.add_zero, read64_pair, BitVec.setWidth_append_eq_right]

attribute [local irreducible] rotateSubWordEntry executeSubWord

set_option maxRecDepth 8192 in
theorem rotate_subword_effect (s : Arm64.State) (setup : RotateWordAccess s)
    (calls : SubWordAccess (rotateSubWordEntry s)) :
    let out := rotateSubWord s
    out.mem.read32 (subWordBuffer out) = subWord32 ((s.readReg32 .x23).rotateRight 8) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 56#64 ∧
      (∀ r : BitVec 5, expansionCursor r.toNat = true → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      (∀ p, OutsideExpandSubWord s p → out.mem.cells p = s.mem.cells p) := by
  let entry := rotateSubWordEntry s
  obtain ⟨input, enteredSP, enteredLive, enteredPC, regs, cells⟩ := rotate_subword_entry_effect s setup
  obtain ⟨value, sp, live, pc, _⟩ := subword_execution_effect entry calls
  have staged : subWordBuffer entry = subWordBuffer s := congrArg (· + 176#64) enteredSP
  have output : subWordBuffer (rotateSubWord s) = subWordBuffer entry := congrArg (· + 176#64) sp
  refine ⟨?_, sp.trans enteredSP, live.trans enteredLive, ?_,
    fun r kept => ((subword_cursor_frame entry calls).regs r kept).trans (regs r kept), ?_⟩
  · rw [subword_low32, subword_low32, staged] at value
    rw [input] at value
    rw [output, staged]
    exact value
  · change (executeSubWord entry).pc = _
    rw [pc]
    change entry.pc = _ at enteredPC
    rw [enteredPC]
    simp [BitVec.add_assoc]
  · intro p outside
    have stack : sboxStack entry = sboxStack s := congrArg (· - 288#64) enteredSP
    have away : OutsideExpandSubWord entry p := by
      refine ⟨?_, ?_, ?_⟩
      · rw [staged]; exact outside.window
      · rw [stack]; exact outside.scratch
      · rw [stack]; exact outside.saved
    exact (subword_cells entry calls p away).trans (cells p outside.window)

end Crypto.AES128CTR.ARM64
