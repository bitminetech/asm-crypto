import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Transform (Keep)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsExpandMessageXmd.ARM64 (observations)

def slot (s : State) := s.readReg64 .x20 + (s.readReg64 .x26 <<< 3)
def found (s : State) := runDecoded (code .lookup) s

theorem lookup_effect (s : State)
    (readPtr : s.mem.canRead (slot s) 8 = true) :
    let t := found s
    t.pc = s.pc + 4#64 ∧ Keep s t ∧ t.readReg64 .x28 = s.readReg64 .x28 ∧ t.mem = s.mem ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧ t.readReg64 .x9 = s.mem.read64 (slot s) := by
  simp [slot,State.readReg64,RegFile.read] at readPtr
  simp (config := {decide := true}) [*,found,code,Keep,runDecoded,
    slot,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,extendVal]

theorem lookup_trace (s : State)
    (readPtr : s.mem.canRead (slot s) 8 = true) :
    decodedEvents (code .lookup) s = [⟨s.pc,(found s).pc,s.sp,s.sp,[⟨false,slot s,8⟩]⟩] := by
  simp [slot,State.readReg64,RegFile.read] at readPtr
  simp (config := {decide := true}) [*,found,code,decodedEvents,instructionObservation,dataAccesses,runDecoded,
    slot,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,extendVal]

#print axioms lookup_effect
#print axioms lookup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
