import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketLaunch

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)



def count (s : State) := runDecoded (code .count) s

theorem count_effect (s : State) (ok : s.mem.canWrite (s.readReg64 .x24 + 268992#64) 8 = true) :
    let t := count s
    Arrays.Keep s t ∧ t.pc = s.pc + 16#64 ∧
    t.readReg64 .x28 = s.readReg64 .x24 + 268992#64 ∧
    t.mem = s.mem.write64 (s.readReg64 .x24 + 268992#64) 2#64 := by
  simp [State.readReg64,RegFile.read] at ok
  simp (config := {decide := true}) [count,Arrays.Keep,code,execAddSubImm,evalAddSub,
    addWithCarry64_add,execMoveWide,execStr,State.setMem,Memory.writeSized,MemWidth.bytes,
    ok,runDecoded,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem count_trace (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ok : s.mem.canWrite (s.readReg64 .x24 + 268992#64) 8 = true)
    (other : t.mem.canWrite (t.readReg64 .x24 + 268992#64) 8 = true)
    (work : s.readReg64 .x24 = t.readReg64 .x24) :
    decodedEvents (code .count) s = decodedEvents (code .count) t := by
  rw [work] at ok
  simp [State.readReg64,RegFile.read] at work ok other
  simp (config := {decide := true}) [code,decodedEvents,instructionObservation,dataAccesses,
    execAddSubImm,evalAddSub,addWithCarry64_add,execMoveWide,execInstWithSvc,pc,sp,work,
    execStr,ok,other,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    State.setMem,evalAddrMode,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]

#print axioms count_effect
#print axioms count_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
