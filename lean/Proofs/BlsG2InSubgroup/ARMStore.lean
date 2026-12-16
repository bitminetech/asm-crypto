import Proofs.BlsG2InSubgroup.ARMCollect
import Proofs.BlsG1Add.ARMSelectorPredicates
import Proofs.BlsG1Add.ARMInfinityMemory
import Proofs.BlsG2InSubgroup.Flag

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Arm64
open Crypto.ARM64.Imported (dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append enteredState save_code_events
  restore_code_events enter_code decodedEvents_length)
open Crypto.Poly1305.ARM64 (run_append)



open Crypto.BlsG1Add.ARM64 (isZero zero_register)
def publish : List Instr :=
  [.str .X64 .x9 (.Offset .x22 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .sp .sp 864 false]

def writeEvents (pc sp addr : Word) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[⟨true,addr,8⟩]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
   ⟨pc+8#64,pc+12#64,sp,sp+864#64,[]⟩]
def publishEvents (pc sp addr : Word) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩] ++ writeEvents (pc+8#64) sp addr

structure Published (s t : State) (w : Word) (pc : Word) : Prop where
  pcEq : t.pc = pc
  sp : t.sp = s.sp + 864#64
  mem : t.mem = s.mem.write64 (s.readReg64 .x22) w
  live : t.status = s.status
  ok : t.readReg64 .x0 = 0#64

theorem write_effect (s : State) (r : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    Published s (runDecoded publish s) (s.readReg64 .x9) (s.pc+12#64) ∧
    decodedEvents publish s = writeEvents s.pc s.sp (s.readReg64 .x22) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at r
  constructor
  case' left => constructor
  all_goals
    simp (config := {decide := true}) [publish,writeEvents,runDecoded,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,execStr,evalAddrMode,
      checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,execMoveWide,execAddSubImm,
      evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,
      State.writeReg64,RegFile.read,RegFile.write,State.advancePC,State.setMem,
      Memory.writeSized,BitVec.add_assoc,r]

theorem predicate_effect (s : State) :
    Scanned s (runDecoded (isZero .x9 .x9) s) (bit (s.readReg64 .x9 == 0#64)) (s.pc+8#64) ∧
    decodedEvents (isZero .x9 .x9) s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[]⟩] := by
  constructor
  case' left => constructor
  case value => exact zero_register s .x9 9 (by decide)
  all_goals
    simp (config := {decide := true}) [isZero,BlsG1Add.ARM64.compare,runDecoded,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,execCondSelect,execAddSubImm,evalAddSub,
      State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPState,
      RegFile.read,RegFile.write,State.advancePC,BitVec.add_assoc]

theorem store_effect (s : State) (r : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    Published s (runDecoded storeFlag s) (bit (s.readReg64 .x9 == 0#64)) (s.pc+20#64) ∧
    decodedEvents storeFlag s = publishEvents s.pc s.sp (s.readReg64 .x22) := by
  obtain ⟨a,b⟩ := predicate_effect s
  obtain ⟨w,e⟩ := write_effect (runDecoded (isZero .x9 .x9) s) (by rw [a.mem,a.flag];exact r)
  rw [show storeFlag = isZero .x9 .x9 ++ publish from rfl,run_append,decodedEvents_append,
    b,e,a.pcEq,a.sp,a.flag]
  exact ⟨⟨by rw [w.pcEq,a.pcEq,BitVec.add_assoc];rfl,by rw [w.sp,a.sp],
    by rw [w.mem,a.mem,a.flag,a.value],w.live.trans a.live,w.ok⟩,rfl⟩

#print axioms store_effect
end Crypto.BlsG2InSubgroup.ARM64
