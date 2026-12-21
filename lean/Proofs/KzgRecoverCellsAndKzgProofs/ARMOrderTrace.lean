import Proofs.KzgRecoverCellsAndKzgProofs.ARMOrderLook

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)
open Crypto.ChaCha20.ARM64 (execute)


theorem watch (s : State)
    (lo : s.mem.canRead (slot s - 8#64) 8 = true)
    (hi : s.mem.canRead (slot s) 8 = true) :
    decodedEvents (code .compare) s =
      observations s.pc s.sp (compared s).pc [[],load (slot s - 8#64),load (slot s),[]] := by
  simp [slot,BitVec.sub_eq_add_neg,BitVec.add_assoc,State.readReg64,RegFile.read] at lo hi
  simp (config := {decide := true}) [compared,code,runDecoded,slot,execInstWithSvc,
    decodedEvents,instructionObservation,dataAccesses,observations,load,execAddSubShift,execLdr,
    evalAddSub,addWithCarry64_add,shiftVal,shift64,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,State.advancePC,State.setPC,State.setPState,
    RegFile.read,RegFile.write,BitVec.sub_eq_add_neg,BitVec.add_assoc,lo,hi]
  all_goals split <;> rfl

#print axioms watch
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Ascending
