import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

theorem saved (kind : Kind) (p : Placement) (base : BitVec 64) (s : State) (access : Granted kind s) :
    (launch kind p base s).readReg64 .x19 = s.readReg64 .x19 ∧
    (launch kind p base s).readReg64 .x20 = s.readReg64 .x20 ∧
    (launch kind p base s).readReg64 .x21 = s.readReg64 .x21 ∧
    (launch kind p base s).readReg64 .x22 = s.readReg64 .x22 ∧
    (launch kind p base s).readReg64 .x23 = s.readReg64 .x23 ∧
    (launch kind p base s).readReg64 .x24 = s.readReg64 .x24 ∧
    (launch kind p base s).readReg64 .x25 = s.readReg64 .x25 ∧
    (launch kind p base s).readReg64 .x26 = s.readReg64 .x26 ∧
    (launch kind p base s).readReg64 .x28 = s.readReg64 .x28 := by
  cases kind
  case' delta =>
    obtain ⟨align,a,b⟩ := access rfl
    simp [State.spAligned] at align
  all_goals simp (config := {decide := true}) [*,launch,Calls.entered,State.setPC,runDecoded,ops,execDataProc3,execMoveWide,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc]

#print axioms saved
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
