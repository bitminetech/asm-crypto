import Proofs.KzgProofImpl.ARMLatch
import Proofs.KzgProofImpl.Operands
import Proofs.KzgBatchInverse.ARMLocate

namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Kzg.ProofImpl.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open Arm64 Crypto.ARM64.Imported

def site : Site → Nat
  | .shift => 108
  | .den => 128
  | .batch => 156
  | .scale => 276

def startPC : Site → Nat
  | .shift => 92
  | .den => 112
  | .batch => 144
  | .scale => 256

def argSize : Site → Nat
  | .shift => 16
  | .den => 16
  | .batch => 12
  | .scale => 20

def delta : Site → Int
  | .shift => arm64SubDelta
  | .den => arm64SubDelta
  | .batch => arm64BatchDelta
  | .scale => arm64MulDelta

def arguments : Site → List Instr
  | .shift => shiftArgs
  | .den => denArgs
  | .batch => batchArgs
  | .scale => scaleArgs

def callCode : Site → List Instr
  | .shift => shiftCall
  | .den => denCall
  | .batch => batchCall
  | .scale => scaleCall

theorem call_bytes (c : Site) :
    callCode c = [callAt (site c) (delta c)] := by
  cases c <;> decide +kernel

def first (s : State) : Site → BitVec 64
  | .shift => s.readReg64 .x20 + (s.readReg64 .x25 <<< 5)
  | .den => s.readReg64 .x22 + (s.readReg64 .x25 <<< 5)
  | .batch => s.readReg64 .x22 + 262144#64
  | .scale => s.readReg64 .x22 + 131072#64 + (s.readReg64 .x25 <<< 5)

def second (s : State) : Site → BitVec 64
  | .shift => s.readReg64 .x24
  | .den => s.readReg64 .x21
  | .batch => s.pc + 9248#64
  | .scale => s.readReg64 .x22 + 393216#64 + (s.readReg64 .x25 <<< 5)

def third (s : State) : Site → BitVec 64
  | .shift => s.readReg64 .x22 + 131072#64 + (s.readReg64 .x25 <<< 5)
  | .den => s.readReg64 .x22 + 262144#64 + (s.readReg64 .x25 <<< 5)
  | .batch => s.readReg64 .x22 + 393216#64
  | .scale => s.readReg64 .x27

def Prepared (c : Site) (s t : State) : Prop :=
  t.readReg64 .x0 = first s c ∧ t.readReg64 .x1 = second s c ∧ t.readReg64 .x2 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26

theorem prepare_effect (c : Site) (s : State) : Prepared c s (runDecoded (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,shiftArgs_bytes,shiftArgsOps,denArgs_bytes,denArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

end Crypto.Kzg.ProofImpl.ARM64
