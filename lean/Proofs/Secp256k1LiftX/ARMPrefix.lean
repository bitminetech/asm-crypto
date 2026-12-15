import Proofs.P256PointLoad.ARMRangeTiming
import Proofs.P256PointLoad.ARMEntryTiming
import Proofs.Secp256k1LiftX.ARMCommon

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 500000

open Crypto.ARM64.Linked (LinkedExecution)
open Arm64 (Instr)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length decodedEvents_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters operations checkedFlow paired_flow)
open Crypto.ARM64.Imported (instructionObservation)


open Crypto.P256.PointLoad.ARM64 (checkCore storeCoordinate)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events frameEnterEvents
  enter_code enteredState frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)

open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)
private def reserveEvent (pc sp : BitVec 64) : InstructionObservation :=
  ⟨pc, pc + 4#64, sp, sp - 192#64, []⟩

private def setupEvents (pc sp : BitVec 64) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩, ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩]

private def testEvents (pc sp key dest : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc + 4#64,sp,sp,[⟨false,key,1⟩]⟩,⟨pc + 4#64,pc + 8#64,sp,sp,[]⟩,
   ⟨pc + 8#64,pc + 12#64,sp,sp,[]⟩,⟨pc + 12#64,dest,sp,sp,[]⟩]

private def setupForm : Arm64.Instr → Bool
  | .logicalShift _ _ rd _ _ _ _ | .adr _ rd _ | .moveWide _ _ rd _ _ => decide (rd ≠ .sp)
  | _ => false

open Arm64 in
private theorem setup_step (i : Instr) (s : State) (permitted : setupForm i = true) :
    instructionObservation i s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  cases i <;> simp only [setupForm, Bool.false_eq_true, decide_eq_true_eq] at permitted
  all_goals simp [instructionObservation, dataAccesses, execInstWithSvc, execMoveWide,
    State.advancePC, State.writeReg, permitted]
  split <;> simp [State.setPState, permitted]

private def setupSequence (pc sp : BitVec 64) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 => ⟨pc, pc + 4#64, sp, sp, []⟩ :: setupSequence (pc + 4#64) sp n

private theorem setup_sequence (ops : List Arm64.Instr) (s : State) (permitted : ops.all setupForm = true) :
    decodedEvents ops s = setupSequence s.pc s.sp ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    have good : setupForm op = true ∧ tail.all setupForm = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using permitted
    let next := Arm64.execInstWithSvc Arm64.noSyscalls op s
    have seen := setup_step op s good.1
    have pc : next.pc = s.pc + 4#64 := congrArg InstructionObservation.nextPC seen
    have sp : next.sp = s.sp := congrArg InstructionObservation.nextSP seen
    rw [decodedEvents, seen, ih next good.2, pc, sp]
    rfl

private theorem setup_events (s : State) : decodedEvents setup s = setupEvents s.pc s.sp := by
  rw [setup_sequence setup s (by decide +kernel)]
  simp only [setupSequence, show setup.length = 4 from rfl, setupEvents, BitVec.add_assoc]
  rfl

open Arm64 in
private theorem tag_events (s : State) (access : s.mem.canRead (s.regs.regs 20#5) 1 = true) :
    decodedEvents testTag s = testEvents s.pc s.sp (s.readReg64 .x20) (runDecoded testTag s).pc := by
  simp (config := {decide := true}) [testTag,decodedEvents,testEvents,runDecoded,instructionObservation,dataAccesses,
    execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,MemWidth.bytes,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,Reg.x20,Reg.x9,Reg.xzr,State.advancePC,State.setPC,State.setPState,
    State.readReg32,execAddSubImm,evalAddSub,access,BitVec.add_assoc]
  all_goals split <;> rfl

theorem Invocation.first_trace {base : BitVec 64} {s : State} (c : Invocation base s) :
    startTrace s = frameEnterEvents s.pc s.sp 96#64 ++
      [reserveEvent (s.pc + 28#64) (s.sp - 96#64)] ++ setupEvents (s.pc + 32#64) (s.sp - 288#64) ++
      testEvents (s.pc + 48#64) (s.sp - 288#64) (inputBuffer s).base (dispatch s).pc := by
  have a : s.spAligned = true := beq_iff_eq.mpr (mask_aligned s.sp c.stackAlignment)
  have b := mask_aligned _ (Crypto.HMACSHA256.stackRegion_aligned s.sp 96 c.stackAlignment (by decide)
      (by have := c.stackAvailable; omega))
  have w (i : Fin 12) : s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_base]
    exact Crypto.ARM64.Imported.caller_region_write _ _ c.saved_valid
      (fun p h => c.stackWrite.write p (c.storage_valid.saved p h))
      _ _ (by change _ ≤ 96; have := i.isLt; omega)
  have saved := save_code_events s 96#64 a b w
  have entered := enter_code s 96#64 a b w
  have sub : decodedEvents [subImm .sp .sp 192] (enteredState s 96#64) =
      [reserveEvent (s.pc + 28#64) (s.sp - 96#64)] := by
    change [instructionObservation _ _] = _
    unfold instructionObservation
    rw [show Arm64.execInstWithSvc Arm64.noSyscalls (subImm .sp .sp 192) (enteredState s 96#64) = _
      from reserve_locals (enteredState s 96#64) 192]
    rfl
  have first : decodedEvents enter s = frameEnterEvents s.pc s.sp 96#64 ++
      [reserveEvent (s.pc + 28#64) (s.sp - 96#64)] := by
    rw [enter,callerEnter,decodedEvents_append,saved,entered,sub]
  have access : (configured s).mem.canRead ((configured s).regs.regs 20#5) 1 = true := by
    change (configured s).mem.canRead ((configured s).readReg64 .x20) 1 = true
    rw [c.config.memory,c.saved.memory,c.config.input,c.saved.input]
    exact writeWords_canRead _ _ _ _ _ _ (c.input.read _ (input_base_hit s))
  have eq : dispatch s = runDecoded testTag (configured s) := by
    rw [dispatch,prologue,Crypto.Poly1305.ARM64.run_append,Crypto.Poly1305.ARM64.run_append]; rfl
  rw [startTrace,prologue,decodedEvents_append,decodedEvents_append,first,Crypto.Poly1305.ARM64.run_append]
  change _ ++ decodedEvents setup (opened s) ++ decodedEvents testTag (configured s) = _
  rw [setup_events,tag_events _ access,← eq,c.config.pc,c.config.stack,c.config.input,
    c.saved.pc,c.saved.stack,c.saved.input,local_base,BitVec.add_assoc]
  rfl

theorem start_public {base : BitVec 64} {s t : State} (left : Invocation base s) (right : Invocation base t)
    (same : SamePublic s t) : startTrace s = startTrace t := by
  rw [left.first_trace,right.first_trace,left.start,right.start,same.stack,same.input,
    left.dispatched.next,right.dispatched.next,same.tag]

end Crypto.Secp256k1.LiftX.ARM64
