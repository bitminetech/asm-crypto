import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicateCore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

open Factors (main)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def setup (b : Block) (s : State) := runDecoded (code b) s
def events (b : Block) (s : State) := decodedEvents (code b) s

def out (b : Block) (s : State) :=
  match b with
  | .forward => s.readReg64 .x22 + 1048576#64
  | .shifted => s.readReg64 .x28

private theorem base_regs (b : Block) (s : State) : main (setup b s) = main s := by
  cases b <;> simp (config := {decide := true}) [setup,code,main,bank,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,execLogicalShift,evalLogical,shiftVal,shift64,execMoveWide,move,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.write,RegFile.read]

theorem setup_effect (c : Context) (b : Block) (s : State)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := setup b s
    main t = main s ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (site b).loop ∧
    t.status = s.status ∧ t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = out b s ∧
    t.readReg64 .x10 = s.readReg64 .x27 ∧ t.readReg64 .x9 = out b s ∧
    t.readReg64 .x11 = 16384#64 := by
  refine ⟨base_regs b s,?_⟩
  cases b <;> simp (config := {decide := true}) [setup,code,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execLogicalShift,evalLogical,shiftVal,shift64,execMoveWide,move,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.write,
    RegFile.read,site,offset,out,Move.Site.loop,pc,BitVec.add_assoc]

theorem setup_trace (b : Block) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : events b s = events b t := by
  cases b <;> simp (config := {decide := true}) [events,code,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,execLogicalShift,evalLogical,shiftVal,shift64,
    execMoveWide,move,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,pc,sp]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
