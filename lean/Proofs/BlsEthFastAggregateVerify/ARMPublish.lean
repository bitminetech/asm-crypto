import Proofs.BlsEthFastAggregateVerify.ARMScan
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Empty

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add DataAccess InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsG2Uncompress.ARM64 (tailValue)
open Crypto.BlsEthFastAggregateVerify.Image
private theorem zero_cmp (w : BitVec 64) :
    (Arm64.AddWithCarry64 w 18446744073709551615#64 true).2.z = (w == 0#64) := by
  have same : BitVec.setWidth 64 (1#65 + (18446744073709551615#65 + BitVec.setWidth 65 w)) = w := by bv_kernel
  simp [Arm64.AddWithCarry64, same]


def publish : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x9 0 false, .condSelect .W64 .CSINC .x9 .xzr .xzr .NE,
   .str .X64 .x9 (.Offset .x4 0)]

theorem publish_checked : Crypto.Poly1305.ARM64.checkStraightLine
    (Crypto.Poly1305.ARM64.routineImage arm64Instructions) 224 publish = true := by decide +kernel

structure Published (s t : State) : Prop where
  result : t.mem = s.mem.write64 (s.readReg64 .x4) (if s.readReg64 .x9 = 0 then 1 else 0)
  sp : t.sp = s.sp
  pc : t.pc = s.pc + 12#64
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0
  live : t.status = s.status

theorem publish_effect (s : State) (h : s.mem.canWrite (s.readReg64 .x4) 8 = true) :
    Published s (runDecoded publish s) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at h
  constructor <;> simp (config := {decide := true}) [publish,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,execCondSelect,ConditionHolds,execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    evalAddrMode,Memory.writeSized,State.setMem,State.setPState,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,Reg.x9,Reg.x4,
    zero_cmp,BitVec.add_assoc,h]

def publishLog (pc sp p : BitVec 64) : List InstructionObservation :=
  [⟨pc,pc+4,sp,sp,[]⟩,⟨pc+4,pc+8,sp,sp,[]⟩,⟨pc+8,pc+12,sp,sp,[⟨true,p,8⟩]⟩]

theorem publish_events (s : State) (h : s.mem.canWrite (s.readReg64 .x4) 8 = true) :
    decodedEvents publish s = publishLog s.pc s.sp (s.readReg64 .x4) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at h
  simp (config := {decide := true}) [publish,publishLog,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,evalAddSub,execCondSelect,ConditionHolds,execStr,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,Memory.writeSized,State.setMem,State.setPState,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,Reg.x9,Reg.x4,MemWidth.bytes,BitVec.add_assoc,h]

#print axioms publish_checked
#print axioms publish_effect
#print axioms publish_events

end Crypto.BlsEthFastAggregateVerify.ARM64.Empty
