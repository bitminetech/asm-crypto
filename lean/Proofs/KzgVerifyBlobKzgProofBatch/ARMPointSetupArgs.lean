import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def Granted (kind : Kind) (s : State) :=
  kind = .delta → s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
    s.mem.canRead (s.sp+48#64) 8 = true

def arg0 (kind : Kind) (s : State) := match kind with
  | .mul => s.readReg64 .x28 + 464#64
  | .delta => s.readReg64 .x26 * 144#64 + s.mem.read64 s.sp
  | .packet => s.readReg64 .x23 + 524640#64
def arg1 (kind : Kind) (s : State) := match kind with
  | .mul => s.readReg64 .x28
  | .delta => s.readReg64 .x28 + 608#64
  | .packet => s.readReg64 .x23 + 524496#64
def arg2 (kind : Kind) (s : State) := match kind with
  | .mul => s.readReg64 .x28 + 608#64
  | .delta => s.readReg64 .x26 * 144#64 + s.mem.read64 (s.sp+48#64)
  | .packet => s.readReg64 .x28 + 440#64

theorem effect (kind : Kind) (s : State) (access : Granted kind s) :
    let t := runDecoded (ops kind) s
    t.readReg64 .x0 = arg0 kind s ∧ t.readReg64 .x1 = arg1 kind s ∧
    t.readReg64 .x2 = arg2 kind s ∧ t.pc = s.pc + BitVec.ofNat 64 (size kind) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  cases kind
  case' delta =>
    obtain ⟨align,a,b⟩ := access rfl
    simp [State.spAligned] at align
  all_goals simp (config := {decide := true}) [*,runDecoded,ops,size,execDataProc3,execMoveWide,arg0,arg1,arg2,
    execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc]

  all_goals simp [BitVec.add_comm,BitVec.mul_comm]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (kind : Kind) (s t : State) (a : Granted kind s) (b : Granted kind t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (ops kind) s = decodedEvents (ops kind) t := by
  cases kind
  case' delta =>
    obtain ⟨align,rd,last⟩ := a rfl
    obtain ⟨align',rd',last'⟩ := b rfl
    simp [State.spAligned] at align align'
    rw [stack] at rd last
  all_goals simp (config := {decide := true}) [*,ops,execDataProc3,execMoveWide,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,
    evalAddSub,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,State.writeReg,State.writeReg64,State.advancePC,State.spAligned,BitVec.add_assoc]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
