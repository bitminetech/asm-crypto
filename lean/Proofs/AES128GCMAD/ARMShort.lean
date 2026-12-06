import Proofs.AES128GCMAD.ARMGuard

namespace Crypto.AES128GCMAD.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restored_register restoreState savedRegister
  read64_eq_of_cells writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller leave_caller releaseLocals reserveLocals)

def savedFrame (s : Arm64.State) : BitVec 64 := s.sp - 96#64

structure ShortInputAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : savedFrame s &&& 15#64 = 0#64
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frameRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputRead : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true
  inputOutsideFrame : ∀ i : Fin 8,
    96 ≤ ((s.readReg64 .x2 + 16#64 + BitVec.ofNat 64 i.val) - savedFrame s).toNat

set_option maxRecDepth 6500 in
set_option maxHeartbeats 7000000 in
theorem restore_after_guard (s branched : Arm64.State) (access : ShortInputAccess s)
    (atFrame : branched.sp + locals.zeroExtend 64 = savedFrame s)
    (frameMemory : branched.mem = frameMem s 96#64) :
    let out := runDecoded (callerLeave locals) branched
    out.readReg64 .x0 = branched.readReg64 .x0 ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = branched.status ∧ out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p : BitVec 64, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  have canRead (i : Fin 12) : branched.mem.canRead (branched.sp + locals.zeroExtend 64 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [atFrame, frameMemory]
    exact writeWords_canRead _ _ _ _ _ _ (access.frameRead i)
  have aligned : ((branched.sp + locals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    simp [atFrame, access.frameAligned]
  have epilogue := leave_caller branched locals aligned canRead
  let released := releaseLocals branched locals
  have releasedSP : released.sp = savedFrame s := atFrame
  have releasedMem : released.mem = frameMem s 96#64 := frameMemory
  have saved (i : Fin 12) : released.mem.read64 (released.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [releasedSP, releasedMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  rw [epilogue]
  refine ⟨rfl, saved 1, ?_, rfl, releasedMem, ?_, ?_⟩
  · change released.sp + 96#64 = s.sp
    simp [releasedSP, savedFrame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro i
    exact (restored_register released 96#64 i).trans (saved i)
  · intro p outside
    change released.mem.cells p = s.mem.cells p
    rw [releasedMem]
    exact writeWords_outside _ _ _ _ _ outside


def shortBranch (s : Arm64.State) : Arm64.State :=
  runDecoded inputLengthCheck (runDecoded inputHeader (runDecoded (callerEnter locals) s))

/-- The linked prologue, sealed-length guard and return for a truncated tag. -/
def rejectShortExecution (s : Arm64.State) : Arm64.State :=
  runDecoded (callerLeave locals) (shortBranch s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem reject_short_execution_effect (s : Arm64.State) (access : ShortInputAccess s)
    (short : (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16) :
    let out := rejectShortExecution s
    (shortBranch s).pc = s.pc + 0x188#64 ∧ out.readReg64 .x0 = 3#64 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p : BitVec 64, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  let entered := reserveLocals (enteredState s 96#64) locals
  have prologue : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have mem : entered.mem = frameMem s 96#64 := rfl
  have inputArg : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have enteredPC : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = s.pc + 32#64
    simp [BitVec.add_assoc]
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [mem, inputArg]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have sameInput : entered.mem.read64 (entered.readReg64 .x2 + 16#64) =
      s.mem.read64 (s.readReg64 .x2 + 16#64) := by
    rw [mem, inputArg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame i)
  let branched := runDecoded inputLengthCheck (runDecoded inputHeader entered)
  have shortEntered : (entered.mem.read64 (entered.readReg64 .x2 + 16#64)).toNat < 16 := by
    rwa [sameInput]
  obtain ⟨branchPC, code, branchMem, branchSP, branchStatus⟩ := short_sealed_effect entered input shortEntered
  have atReturn : branched.pc = s.pc + 0x188#64 := by
    change branched.pc = _ at branchPC
    rw [branchPC, enteredPC]
    simp [BitVec.add_assoc]
  have atFrame : branched.sp + locals.zeroExtend 64 = savedFrame s := by
    rw [branchSP]
    change savedFrame s - 816#64 + 816#64 = savedFrame s
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have frameMemory : branched.mem = frameMem s 96#64 := branchMem.trans mem
  obtain ⟨unchanged, link, stack, status, frame, saved, memory⟩ :=
    restore_after_guard s branched access atFrame frameMemory
  unfold rejectShortExecution shortBranch
  rw [prologue]
  exact ⟨atReturn, unchanged.trans code, link, stack, status.trans branchStatus, frame, saved, memory⟩

end Crypto.AES128GCMAD.ARM64
