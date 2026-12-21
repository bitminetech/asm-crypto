import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapNext

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def dest (s : State) := s.readReg64 .x22 + 1581056#64 + (s.readReg64 .x15 <<< 3)

theorem save (s : State) (grant : s.mem.canWrite (dest s) 8 = true) :
    let t := move .save s
    Stable s t ∧ t.mem = s.mem.write64 (dest s) (s.readReg64 .x26) ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧ t.readReg64 .x15 = s.readReg64 .x15 + 1 ∧
    t.pc = s.pc + 12#64 := by
  simp [dest,State.readReg64,RegFile.read,BitVec.add_assoc] at grant
  simp (config := {decide := true}) [Stable,bank,move,runDecoded,code,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    dest,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,extendVal,execStr,State.setMem,Memory.writeSized,BitVec.add_assoc,grant]

theorem save_trace (s t : State) (grant : s.mem.canWrite (dest s) 8 = true)
    (other : t.mem.canWrite (dest t) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (eq : dest s = dest t) :
    blockLog .save s = blockLog .save t := by
  have trace (z : State) (grant : z.mem.canWrite (dest z) 8 = true) :
      blockLog .save z = observations z.pc z.sp (z.pc + 12#64) [[],[⟨true,dest z,8⟩]] := by
    simp [dest,State.readReg64,RegFile.read,BitVec.add_assoc] at grant
    simp (config := {decide := true}) [blockLog,observations,decodedEvents,instructionObservation,dataAccesses,code,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    dest,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
    State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,
    RegFile.write,extendVal,execStr,State.setMem,Memory.writeSized,BitVec.add_assoc,grant]
  rw [trace s grant,trace t other,pc,sp,eq]

#print axioms save
#print axioms save_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
