import Proofs.AES128GCMAE.ARMGuard

namespace Crypto.AES128GCMAE.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restored_register restoreState savedRegister
  read64_eq_of_cells writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller leave_caller releaseLocals reserveLocals)

theorem entry_capacity_effect (s : Arm64.State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    let out := runGuard (runDecoded entryArguments s)
    out.pc = (if (entryCapacity s).toNat < 40 + (entryCount s).toNat then
      s.pc + 0x14c#64 else s.pc + 48#64) ∧
      out.readReg64 .x0 = 1#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded entryArguments s
  obtain ⟨_, _, _, _, _, count, capacity, status, sp, memory, pc, live⟩ := entry_arguments_effect s input output
  obtain ⟨branch, memAfter, spAfter, liveAfter, statusAfter⟩ := guard_effect loaded
  refine ⟨?_, statusAfter.trans status, memAfter.trans memory, spAfter.trans sp, liveAfter.trans live⟩
  rw [branch, count, capacity, pc]
  by_cases short : (entryCapacity s).toNat < 40 + (entryCount s).toNat <;>
    simp [short, BitVec.add_assoc]

def savedFrame (s : Arm64.State) : BitVec 64 := s.sp - 96#64

structure RejectionAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : savedFrame s &&& 15#64 = 0#64
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frameRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputRead : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true
  outputRead : s.mem.canRead (s.readReg64 .x4) 8 = true
  inputOutsideFrame : ∀ i : Fin 8,
    96 ≤ ((s.readReg64 .x2 + 16#64 + BitVec.ofNat 64 i.val) - savedFrame s).toNat
  outputOutsideFrame : ∀ i : Fin 8,
    96 ≤ ((s.readReg64 .x4 + BitVec.ofNat 64 i.val) - savedFrame s).toNat

def capacityBranch (s : Arm64.State) : Arm64.State :=
  runGuard (runDecoded entryArguments (runDecoded (callerEnter locals) s))

/-- The decoded prologue, capacity guard and epilogue taken on a short destination. -/
def rejectExecution (s : Arm64.State) : Arm64.State :=
  runDecoded (callerLeave locals) (capacityBranch s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem reject_execution_effect (s : Arm64.State) (access : RejectionAccess s)
    (short : (entryCapacity s).toNat < 40 + (entryCount s).toNat) :
    let out := rejectExecution s
    (capacityBranch s).pc = s.pc + 0x16c#64 ∧ out.readReg64 .x0 = 1#64 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p : BitVec 64, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  let entered := reserveLocals (enteredState s 96#64) locals
  have prologue : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have mem : entered.mem = frameMem s 96#64 := rfl
  have inputArg : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have outputArg : entered.readReg64 .x4 = s.readReg64 .x4 := rfl
  have enteredPC : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = s.pc + 32#64
    simp [BitVec.add_assoc]
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [mem, inputArg]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have output : entered.mem.canRead (entered.readReg64 .x4) 8 = true := by
    rw [mem, outputArg]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have sameInput : entryCount entered = entryCount s := by
    rw [entryCount, entryCount, mem, inputArg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame i)
  have sameOutput : entryCapacity entered = entryCapacity s := by
    rw [entryCapacity, entryCapacity, mem, outputArg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame i)
  let branched := runGuard (runDecoded entryArguments entered)
  obtain ⟨branchPC, code, branchMem, branchSP, branchStatus⟩ := entry_capacity_effect entered input output
  have atReturn : branched.pc = s.pc + 0x16c#64 := by
    rw [branchPC, sameInput, sameOutput, if_pos short, enteredPC]
    simp [BitVec.add_assoc]
  have atFrame : branched.sp + locals.zeroExtend 64 = savedFrame s := by
    rw [branchSP]
    change savedFrame s - 816#64 + 816#64 = savedFrame s
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have frameMemory : branched.mem = frameMem s 96#64 := branchMem.trans mem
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
  unfold rejectExecution capacityBranch
  rw [prologue]
  rw [epilogue]
  refine ⟨atReturn, ?_, saved 1, ?_, branchStatus, releasedMem, ?_, ?_⟩
  · have unchanged : (restoreState released 96#64).readReg64 .x0 = branched.readReg64 .x0 := rfl
    exact unchanged.trans code
  · change released.sp + 96#64 = s.sp
    simp [releasedSP, savedFrame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro i
    exact (restored_register released 96#64 i).trans (saved i)
  · intro p outside
    change released.mem.cells p = s.mem.cells p
    rw [releasedMem]
    exact writeWords_outside _ _ _ _ _ outside

end Crypto.AES128GCMAE.ARM64
