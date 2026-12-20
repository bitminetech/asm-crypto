import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeRegisters

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

theorem preserves (eval : Bool) (p : Placement) (base : BitVec 64) (s : State) (access : Granted eval s) :
    Preserves s (launch eval p base s) := by
  obtain ⟨align,first,second⟩ := access
  have aligned := beq_iff_eq.mp align
  cases eval <;> constructor <;> simp (config := {decide := true}) [launch,Calls.entered,stored,prepared,sized,middle,State.setMem,State.setPC,runDecoded,headOps,indexed,move,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,execLogicalShift,
    evalLogical,shiftVal,shift64,execDataProc3,execMoveWide,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc,aligned,first] at second ⊢
  all_goals simp [second,first,aligned]

#print axioms preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
