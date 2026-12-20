import Proofs.KzgBatchInverse.ARMSetup
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedGate

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Kzg.FrInverse.ARM64 (copyAt)

def literal (base : Address) := base + 11664#64
def selectOps : List Instr := [.adr false .x11 11032,.addSubImm .W64 .ADD .x11 .x11 40 false,
  .addSubImm .W64 .ADD .x12 .x27 0 false]
def reset : List Instr := [.moveWide .W64 .MOVZ .x26 1 0]
def ops := selectOps ++ (copyAt 0 ++ copyAt 16) ++ reset

theorem placed {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) 592 ops = true := by
  have all : arm64ShaCalls.all (fun q => checkStraightLine (Calls.program q) 592 ops) = true := by decide +kernel
  exact List.all_eq_true.mp all _ profile

theorem selected (s : State) (base : Address) (pc : s.pc = base + 592#64) :
    let t := runDecoded selectOps s
    t.readReg64 .x11 = literal base ∧ t.readReg64 .x12 = s.readReg64 .x27 ∧
    t.pc = base + 604#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  simp (config := {decide := true}) [selectOps,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    addWithCarry64_add,State.advancePC,State.readReg64,State.writeReg64,State.readReg,State.writeReg,
    RegFile.read,RegFile.write,literal,pc,BitVec.add_assoc]

theorem reset_effect (s : State) :
    runDecoded reset s = (s.writeReg64 .x26 1#64).advancePC := by
  simp (config := {decide := true}) [reset,runDecoded,execInstWithSvc,execMoveWide,State.advancePC,
    State.writeReg,State.writeReg64]

#print axioms placed
#print axioms selected
#print axioms reset_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
