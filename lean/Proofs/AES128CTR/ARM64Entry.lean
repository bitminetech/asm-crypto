import Proofs.AES128CTR.ARM64Capacity
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem restored_register restoreState savedRegister
  read64_eq_of_cells writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller leave_caller releaseLocals reserveLocals)

def ctrLocals : BitVec 12 := 704#12
def ctrXorLocals : BitVec 12 := 64#12

private def move (dst src : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .ORR dst .xzr src .LSL 0

def entryArguments : List Arm64.Instr :=
  [move .x19 .x0, move .x20 .x1, move .x21 .x2, move .x22 .x3,
   .moveWide .W64 .MOVZ .x0 1#16 0,
   .ldr .W64 .X64 false .x23 (.Offset .x21 16),
   .ldr .W64 .X64 false .x9 (.Offset .x22 0)]

set_option maxRecDepth 4096 in
theorem ctr_frame_bound :
    (ctrInstructions.take 8).mapM decodeChunk = some (callerEnter ctrLocals) ∧
      (ctrInstructions.drop (0x88 / 4)).mapM decodeChunk = some (callerLeave ctrLocals) ∧
      (ctrXorInstructions.take 8).mapM decodeChunk = some (callerEnter ctrXorLocals) ∧
      (ctrXorInstructions.drop (0xd8 / 4)).mapM decodeChunk = some (callerLeave ctrXorLocals) := by
  decide +kernel

theorem entry_arguments_bound :
    ((ctrInstructions.drop 8).take 7).mapM decodeChunk = some entryArguments := by
  decide +kernel

def inputCount (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x2 + 16#64)
def outputCapacity (s : Arm64.State) : BitVec 64 := s.mem.read64 (s.readReg64 .x3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem entry_arguments_effect (s : Arm64.State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    let out := runDecoded entryArguments s
    out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x20 = s.readReg64 .x1 ∧
      out.readReg64 .x21 = s.readReg64 .x2 ∧ out.readReg64 .x22 = s.readReg64 .x3 ∧
      out.readReg64 .x23 = inputCount s ∧ out.readReg64 .x9 = outputCapacity s ∧
      out.readReg64 .x0 = 1#64 ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.pc = s.pc + 28#64 ∧ out.status = s.status := by
  simp only [Arm64.Reg.x2, Arm64.Reg.x3] at input output
  simp (config := {decide := true}) [entryArguments, move, inputCount, outputCapacity, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execMoveWide, Arm64.evalLogical,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.shiftVal, Arm64.shift64,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x9,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23,
    input, output, BitVec.add_assoc]

theorem entry_capacity_effect (s : Arm64.State)
    (input : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true)
    (output : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    let out := runGuard (runDecoded entryArguments s)
    out.pc = (if (outputCapacity s).toNat < 24 + (inputCount s).toNat then
      s.pc + 0x68#64 else s.pc + 44#64) ∧
      out.readReg64 .x0 = 1#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let loaded := runDecoded entryArguments s
  obtain ⟨_, _, _, _, count, capacity, status, sp, memory, pc, live⟩ := entry_arguments_effect s input output
  obtain ⟨branch, memAfter, spAfter, liveAfter, statusAfter⟩ := guard_effect loaded
  refine ⟨?_, statusAfter.trans status, memAfter.trans memory, spAfter.trans sp, liveAfter.trans live⟩
  rw [branch, count, capacity, pc]
  by_cases short : (outputCapacity s).toNat < 24 + (inputCount s).toNat <;>
    simp [short, BitVec.add_assoc]

def savedFrame (s : Arm64.State) : BitVec 64 := s.sp - 96#64

structure RejectionAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : savedFrame s &&& 15#64 = 0#64
  frameWrite : ∀ i : Fin 12, s.mem.canWrite (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  frameRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputRead : s.mem.canRead (s.readReg64 .x2 + 16#64) 8 = true
  outputRead : s.mem.canRead (s.readReg64 .x3) 8 = true
  inputOutsideFrame : ∀ i : Fin 8,
    96 ≤ ((s.readReg64 .x2 + 16#64 + BitVec.ofNat 64 i.val) - savedFrame s).toNat
  outputOutsideFrame : ∀ i : Fin 8,
    96 ≤ ((s.readReg64 .x3 + BitVec.ofNat 64 i.val) - savedFrame s).toNat

def ctrCapacityBranch (s : Arm64.State) : Arm64.State :=
  runGuard (runDecoded entryArguments (runDecoded (callerEnter ctrLocals) s))

/-- The decoded prologue, capacity guard and epilogue taken on a short destination. -/
def rejectExecution (s : Arm64.State) : Arm64.State :=
  runDecoded (callerLeave ctrLocals) (ctrCapacityBranch s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem reject_execution_effect (s : Arm64.State) (access : RejectionAccess s)
    (short : (outputCapacity s).toNat < 24 + (inputCount s).toNat) :
    let out := rejectExecution s
    (ctrCapacityBranch s).pc = s.pc + 0x88#64 ∧ out.readReg64 .x0 = 1#64 ∧
      out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧
      out.mem = frameMem s 96#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p : BitVec 64, 96 ≤ (p - savedFrame s).toNat → out.mem.cells p = s.mem.cells p) := by
  let entered := reserveLocals (enteredState s 96#64) ctrLocals
  have prologue : runDecoded (callerEnter ctrLocals) s = entered :=
    enter_caller s ctrLocals access.aligned access.frameAligned access.frameWrite
  have mem : entered.mem = frameMem s 96#64 := rfl
  have inputArg : entered.readReg64 .x2 = s.readReg64 .x2 := rfl
  have outputArg : entered.readReg64 .x3 = s.readReg64 .x3 := rfl
  have enteredPC : entered.pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = s.pc + 32#64
    simp [BitVec.add_assoc]
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [mem, inputArg]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  have output : entered.mem.canRead (entered.readReg64 .x3) 8 = true := by
    rw [mem, outputArg]
    exact writeWords_canRead _ _ _ _ _ _ access.outputRead
  have sameInput : inputCount entered = inputCount s := by
    rw [inputCount, inputCount, mem, inputArg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.inputOutsideFrame i)
  have sameOutput : outputCapacity entered = outputCapacity s := by
    rw [outputCapacity, outputCapacity, mem, outputArg]
    exact read64_eq_of_cells _ fun i => writeWords_outside _ _ _ _ _ (access.outputOutsideFrame i)
  let branched := runGuard (runDecoded entryArguments entered)
  obtain ⟨branchPC, code, branchMem, branchSP, branchStatus⟩ := entry_capacity_effect entered input output
  have atReturn : branched.pc = s.pc + 0x88#64 := by
    rw [branchPC, sameInput, sameOutput, if_pos short, enteredPC]
    simp [BitVec.add_assoc]
  have atFrame : branched.sp + ctrLocals.zeroExtend 64 = savedFrame s := by
    rw [branchSP]
    change savedFrame s - 704#64 + 704#64 = savedFrame s
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have frameMemory : branched.mem = frameMem s 96#64 := branchMem.trans mem
  have canRead (i : Fin 12) : branched.mem.canRead (branched.sp + ctrLocals.zeroExtend 64 +
      BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [atFrame, frameMemory]
    exact writeWords_canRead _ _ _ _ _ _ (access.frameRead i)
  have aligned : ((branched.sp + ctrLocals.zeroExtend 64) &&& 15#64 == 0#64) = true := by
    simp [atFrame, access.frameAligned]
  have epilogue := leave_caller branched ctrLocals aligned canRead
  let released := releaseLocals branched ctrLocals
  have releasedSP : released.sp = savedFrame s := atFrame
  have releasedMem : released.mem = frameMem s 96#64 := frameMemory
  have saved (i : Fin 12) : released.mem.read64 (released.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [releasedSP, releasedMem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  unfold rejectExecution ctrCapacityBranch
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

end Crypto.AES128CTR.ARM64
