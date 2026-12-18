import Proofs.BlsXmd.ARMProgram

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

private theorem short_dst (n : Address) :
    ConditionHolds .LS (AddWithCarry64 n 18446744073709551360#64 true).2 =
      decide (n.toNat ≤ 255) := by
  have zero : (AddWithCarry64 n (~~~255#64) true).2.z = (n-255#64 == 0#64) :=
    congrArg (fun w => w == 0#64) (addWithCarry64_sub n 255#64)
  change ConditionHolds .LS (AddWithCarry64 n (~~~255#64) true).2 = _
  rw [ConditionHolds,carry64_sub_ge,zero]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sub_eq_iff_eq_add]
  rw [← BitVec.toNat_inj]
  have concrete : (255#64).toNat = 255 := by decide
  omega

def tagEnd (s : CPU) :=
  let n := s.mem.read64 (s.readReg64 .x20+16)
  s.pc + if n.toNat ≤ 255 then 108#64 else 20#64

def tagTestState (s : CPU) : CPU :=
  let ptr := s.readReg64 .x20
  let off := s.mem.read64 (ptr+8)
  let n := s.mem.read64 (ptr+16)
  let t := (s.writeReg64 .x24 off).writeReg64 .x25 n
  let t := (t.writeReg64 .x24 (ptr+off)).writeReg64 .x26 (s.readReg64 .x22+360)
  (t.setPState (AddWithCarry64 n (~~~255#64) true).2).setPC (tagEnd s)

def tagTestEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[⟨false,s.readReg64 .x20+8,8⟩,⟨false,s.readReg64 .x20+16,8⟩]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[]⟩,
   ⟨s.pc+16,tagEnd s,s.sp,s.sp,[]⟩]

theorem tagTest_step (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x20+8#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x20+16#64) 8 = true) :
    runDecoded testTag s = tagTestState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,tagTestState,testTag,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,sumReg,execAddSubShift,shiftVal,shift64,execLdp,tagEnd,short_dst,
    Arm64.State.setPState,p0,p1,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,Memory.readSized,MemWidth.bytes]
  split <;> rfl

theorem tagTest_events (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x20+8#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x20+16#64) 8 = true) :
    decodedEvents testTag s = tagTestEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,tagTestEvents,instructionObservation,dataAccesses,testTag,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,sumReg,execAddSubShift,shiftVal,shift64,execLdp,
    tagEnd,short_dst,Arm64.State.setPState,p0,p1,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes
    ]
  split <;> first | rfl | exact ⟨rfl,rfl⟩

def shortState (s : CPU) : CPU :=
  let t := s.writeReg64 .x10 (s.readReg64 .x22+64)
  (t.writeReg64 .x12 (s.readReg64 .x25)).setPC (s.pc+8)

def shortEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[]⟩]

theorem short_step (s : CPU) :
    runDecoded shortTag s = shortState s := by
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,shortState,shortTag,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,move,execLogicalShift,evalLogical,shiftVal,shift64]

theorem short_events (s : CPU) :
    decodedEvents shortTag s = shortEvents s := by
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,shortEvents,instructionObservation,dataAccesses,shortTag,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,move,execLogicalShift,evalLogical,shiftVal,
    shift64]

def hashedState (s : CPU) : CPU :=
  (s.writeReg64 .x25 32#64).setPC (s.pc+36)

def hashedEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+36,s.sp,s.sp,[]⟩]

theorem hashed_step (s : CPU) :
    runDecoded hashedTag s = hashedState s := by
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,hashedState,hashedTag,execInstWithSvc,Arm64.State.writeReg,
    Arm64.State.writeReg64,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,constant,execMoveWide]

theorem hashed_events (s : CPU) :
    decodedEvents hashedTag s = hashedEvents s := by
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,hashedEvents,instructionObservation,dataAccesses,hashedTag,execInstWithSvc,
    Arm64.State.writeReg,Arm64.State.writeReg64,
    RegFile.write,Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,
    constant,execMoveWide]

#print axioms tagTest_step
#print axioms tagTest_events
#print axioms short_step
#print axioms short_events
#print axioms hashed_step
#print axioms hashed_events

end Crypto.BlsXmd.ARM64
