import Proofs.KzgVerifyCellKzgProofBatch.ARMShiftControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported

open Table (Prefix)

open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Search.Block (record)

def slot (s : State) := s.readReg64 .x21 + (s.readReg64 .x27 <<< 3)
def found (s : State) := runDecoded (code .lookup) s

theorem lookup_effect (s : State)
    (readPtr : s.mem.canRead (slot s) 8 = true) :
    let t := found s
    t.pc = s.pc + 4#64 ∧ Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x9 = s.mem.read64 (slot s) := by
  simp [slot,State.readReg64,RegFile.read] at readPtr
  simp (config := {decide := true}) [*,found,code,Arrays.Keep,runDecoded,
    slot,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,extendVal]

theorem lookup_trace (s : State)
    (readPtr : s.mem.canRead (slot s) 8 = true) :
    decodedEvents (code .lookup) s = record s.pc s.sp (found s).pc
      [[⟨false,slot s,8⟩]] := by
  simp [slot,State.readReg64,RegFile.read] at readPtr
  simp (config := {decide := true}) [*,found,code,decodedEvents,instructionObservation,dataAccesses,record,runDecoded,
    slot,execInstWithSvc,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,extendVal]

#print axioms lookup_effect
#print axioms lookup_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Shift
