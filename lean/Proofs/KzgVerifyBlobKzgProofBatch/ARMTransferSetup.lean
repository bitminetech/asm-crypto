import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferBody

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def selectOps : Piece → List Instr
  | .generator => [.adr false .x9 7768,.addSubImm .W64 .ADD .x11 .x9 0 false,
    .addSubImm .W64 .ADD .x12 .x28 464 false]
  | .one => [.adr false .x11 7220,.addSubImm .W64 .ADD .x11 .x11 56 false,
    .addSubImm .W64 .ADD .x12 .x28 560 false]
  | .proofs => [.addSubImm .W64 .ADD .x9 .x23 128 true,.addSubImm .W64 .ADD .x9 .x9 64 false,
    .addSubImm .W64 .ADD .x11 .x9 0 false,.addSubImm .W64 .ADD .x12 .x28 8 false]
  | .twist => [.adr false .x9 7216,.addSubImm .W64 .ADD .x11 .x9 0 false,
    .addSubImm .W64 .ADD .x12 .x28 584 false]
  | .real => [.adr false .x11 6812,.addSubImm .W64 .ADD .x11 .x11 56 false,
    .addSubImm .W64 .ADD .x12 .x28 776 false]

def origin (base : BitVec 64) (s : State) : Piece → BitVec 64
  | .generator => base + 8656#64
  | .one => base + 8224#64
  | .proofs => s.readReg64 .x23 + 524352#64
  | .twist => base + 8464#64
  | .real => base + 8224#64
def destAddr (s : State) : Piece → BitVec 64
  | .generator => s.readReg64 .x28 + 464#64
  | .one => s.readReg64 .x28 + 560#64
  | .proofs => s.readReg64 .x28 + 8#64
  | .twist => s.readReg64 .x28 + 584#64
  | .real => s.readReg64 .x28 + 776#64

theorem selected_code (c : Piece) {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) (start c) (selectOps c) = true := by
  have all : (arm64ShaCalls).all (fun q => checkStraightLine (Calls.program q) (start c) (selectOps c)) = true := by
    cases c <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

def selected (c : Piece) (s : State) := runDecoded (selectOps c) s

theorem effect (c : Piece) (s : State) (base : BitVec 64)
    (pc : s.pc = base + BitVec.ofNat 64 (start c)) :
    let t := selected c s
    t.readReg64 .x11 = origin base s c ∧ t.readReg64 .x12 = destAddr s c ∧
    t.pc = base + BitVec.ofNat 64 (body c) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  cases c <;> simp (config := {decide := true}) [selected,selectOps,runDecoded,execInstWithSvc,
    execAddSubImm,evalAddSub,addWithCarry64_add,State.advancePC,State.readReg64,State.writeReg64,
    State.readReg,State.writeReg,RegFile.read,RegFile.write,origin,destAddr,pc,start,body,BitVec.add_assoc]

#print axioms selected_code
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
