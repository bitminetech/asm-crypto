import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightOps

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def Granted (products : Bool) (s : State) :=
  products = true → s.spAligned = true ∧ s.mem.canRead (s.sp+40#64) 8 = true ∧
    s.mem.canRead (s.sp+16#64) 8 = true ∧ s.mem.canRead (s.sp+32#64) 8 = true

def arg2 (products : Bool) (s : State) :=
  (if products then s.mem.read64 (s.sp+40#64) else s.readReg64 .x27) + (s.readReg64 .x26 <<< 5)
def arg0 (products : Bool) (s : State) :=
  if products then s.mem.read64 (s.sp+16#64) + (s.readReg64 .x26 <<< 5)
  else arg2 false s - 32#64
def arg1 (products : Bool) (s : State) :=
  if products then s.mem.read64 (s.sp+32#64) + (s.readReg64 .x26 <<< 5)
  else s.readReg64 .x23 + 524288#64

theorem effect (products : Bool) (s : State) (access : Granted products s) :
    let t := runDecoded (ops products) s
    t.readReg64 .x0 = arg0 products s ∧ t.readReg64 .x1 = arg1 products s ∧
    t.readReg64 .x2 = arg2 products s ∧ t.pc = s.pc + BitVec.ofNat 64 (size products) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  have sub (x : BitVec 64) : (AddWithCarry64 x 18446744073709551583#64 true).1 = x - 32#64 :=
    addWithCarry64_sub x 32#64
  cases products
  case' true =>
    obtain ⟨align,a,b,c⟩ := access rfl
    simp [State.spAligned] at align
  all_goals simp (config := {decide := true}) [*,runDecoded,ops,size,Calculate.indexed,arg0,arg1,arg2,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc]

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (products : Bool) (s t : State) (a : Granted products s) (b : Granted products t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents (ops products) s = decodedEvents (ops products) t := by
  cases products
  case' true =>
    obtain ⟨align,rd,first,last⟩ := a rfl
    obtain ⟨align',rd',first',last'⟩ := b rfl
    simp [State.spAligned] at align align'
    rw [stack] at rd first last
  all_goals simp (config := {decide := true}) [*,ops,Calculate.indexed,
    decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubImm,
    evalAddSub,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,State.writeReg,State.writeReg64,State.advancePC,State.spAligned,BitVec.add_assoc]

#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
