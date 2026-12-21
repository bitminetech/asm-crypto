import Proofs.KzgRecoverCellsAndKzgProofs.ARMGapLook

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.ChaCha20.ARM64 (execute)


theorem watch (s : State)
    (hi : s.mem.canRead (slot s) 8 = true) :
    decodedEvents (code .find) s =
      observations s.pc s.sp (move .find s).pc [load (slot s),[]] := by
  simp [slot,State.readReg64,RegFile.read] at hi
  simp (config := {decide := true}) [move,code,runDecoded,slot,execInstWithSvc,
    decodedEvents,instructionObservation,dataAccesses,observations,load,execAddSubShift,execLdr,
    evalAddSub,extendVal,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setPState,
    RegFile.read,RegFile.write,BitVec.add_assoc,hi]
  all_goals split <;> rfl

#print axioms watch
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scan
