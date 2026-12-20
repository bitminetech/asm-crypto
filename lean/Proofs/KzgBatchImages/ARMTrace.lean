import Proofs.KzgBatchImages.ARMCapacity
import Proofs.KzgVerifyCellKzgProofBatch.ARMCapacity

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def guardLog (s : State) :=
  observations s.pc s.sp (runDecoded guardOps s).pc [load (s.readReg64 .x24),[],[],[]]

theorem guard_events (s : State)
    (read : s.mem.canRead (s.readReg64 .x24) 8 = true) :
    decodedEvents guardOps s = guardLog s := by
  change s.mem.canRead (s.regs.regs 24#5) 8 = true at read
  all_goals simp (config := {decide := true}) [guardLog,guardOps,amount,scale,loadSize,compareSize,capacityBranch,
    observations,load,runDecoded,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,
    execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,read,execAddSubShift,execAddSubImm,shiftVal,shift64,evalAddSub,execBitfield,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPState,State.setPC]
  all_goals split <;> rfl

theorem guard_same (s t : State)
    (rs : s.mem.canRead (s.readReg64 .x24) 8 = true)
    (rt : t.mem.canRead (t.readReg64 .x24) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ptr : s.readReg64 .x24 = t.readReg64 .x24)
    (fs : CountFits (s.readReg64 .x26))
    (ft : CountFits (t.readReg64 .x26))
    (n : s.readReg64 .x26 = t.readReg64 .x26)
    (cap : capacity s = capacity t) :
    decodedEvents guardOps s = decodedEvents guardOps t := by
  rw [guard_events s rs, guard_events t rt, guardLog, guardLog,
    (guard_effect s fs rs).1, (guard_effect t ft rt).1, pc, sp, ptr, n, cap]

#print axioms guard_events
#print axioms guard_same

end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64

namespace Crypto.Kzg.BatchImages.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def guardLog (s : State) (blob : Bool) :=
  observations s.pc s.sp (runDecoded (guardOps blob) s).pc [[],[],load (s.readReg64 (if blob then .x23 else .x22)),[]]

theorem guard_events (s : State) (blob : Bool)
    (read : s.mem.canRead (s.readReg64 (if blob then .x23 else .x22)) 8 = true) :
    decodedEvents (guardOps blob) s = guardLog s blob := by
  cases blob <;> simp (config := {decide := true}) [State.readReg64, RegFile.read] at read
  all_goals simp (config := {decide := true}) [guardLog,guardOps,amount,scale,loadSize,compareSize,capacityBranch,
    observations,load,runDecoded,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,
    execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,read,execAddSubShift,execAddSubImm,shiftVal,shift64,evalAddSub,execBitfield,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,State.advancePC,State.setPState,State.setPC]
  all_goals split <;> rfl

theorem guard_same (s t : State) (blob : Bool)
    (rs : s.mem.canRead (s.readReg64 (if blob then .x23 else .x22)) 8 = true)
    (rt : t.mem.canRead (t.readReg64 (if blob then .x23 else .x22)) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ptr : s.readReg64 (if blob then .x23 else .x22) = t.readReg64 (if blob then .x23 else .x22))
    (fs : BlobCount (count s blob))
    (ft : BlobCount (count t blob))
    (n : count s blob = count t blob)
    (cap : capacity s blob = capacity t blob) :
    decodedEvents (guardOps blob) s = decodedEvents (guardOps blob) t := by
  rw [guard_events s blob rs, guard_events t blob rt, guardLog, guardLog,
    (guard_effect s blob fs rs).1, (guard_effect t blob ft rt).1, pc, sp, ptr, n, cap]

#print axioms guard_events
#print axioms guard_same

end Crypto.Kzg.BatchImages.ARM64
