import Proofs.KzgQuotientInDomain.ARMLatch
import Proofs.KzgQuotientInDomain.Site
import Proofs.KzgBatchInverse.ARMLocate

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Kzg.QuotientInDomain.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open Arm64 Crypto.ARM64.Imported

def site : Site → Nat
  | .sub => 84
  | .mul => 100
  | .batch => 128
  | .diff => 164
  | .scale => 180
  | .weight => 196
  | .add => 212

def startPC : Site → Nat
  | .sub => 72
  | .mul => 88
  | .batch => 116
  | .diff => 148
  | .scale => 168
  | .weight => 184
  | .add => 200

def argSize : Site → Nat
  | .sub => 12
  | .mul => 12
  | .batch => 12
  | .diff => 16
  | .scale => 12
  | .weight => 12
  | .add => 12

def delta : Site → Int
  | .sub => arm64SubDelta
  | .mul => arm64MulDelta
  | .batch => arm64BatchDelta
  | .diff => arm64SubDelta
  | .scale => arm64MulDelta
  | .weight => arm64MulDelta
  | .add => arm64AddDelta

def arguments : Site → List Instr
  | .sub => subArgs
  | .mul => mulArgs
  | .batch => batchArgs
  | .diff => diffArgs
  | .scale => scaleArgs
  | .weight => weightArgs
  | .add => addArgs

def callCode : Site → List Instr
  | .sub => subCall
  | .mul => mulCall
  | .batch => batchCall
  | .diff => diffCall
  | .scale => scaleCall
  | .weight => weightCall
  | .add => addCall

theorem call_bytes (c : Site) :
    callCode c = [callAt (site c) (delta c)] := by
  cases c <;> decide +kernel

def first (s : State) : Site → BitVec 64
  | .sub => s.readReg64 .x20
  | .mul => s.readReg64 .x20
  | .batch => s.readReg64 .x24
  | .diff => s.readReg64 .x21 + (s.readReg64 .x26 <<< 5)
  | .scale => s.sp
  | .weight => s.sp + 32#64
  | .add => s.readReg64 .x19

def second (s : State) : Site → BitVec 64
  | .sub => s.readReg64 .x23 + (s.readReg64 .x26 <<< 5)
  | .mul => s.sp
  | .batch => s.pc + 9596#64
  | .diff => s.readReg64 .x22
  | .scale => s.readReg64 .x27
  | .weight => s.readReg64 .x25 + (s.readReg64 .x26 <<< 5)
  | .add => s.sp

def third (s : State) : Site → BitVec 64
  | .sub => s.sp
  | .mul => s.readReg64 .x24 + (s.readReg64 .x26 <<< 5)
  | .batch => s.readReg64 .x25
  | .diff => s.sp
  | .scale => s.sp + 32#64
  | .weight => s.sp
  | .add => s.sp + 32#64

def Prepared (c : Site) (s t : State) : Prop :=
  t.readReg64 .x0 = first s c ∧ t.readReg64 .x1 = second s c ∧ t.readReg64 .x2 = third s c ∧
  t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
  t.readReg64 .x27 = (if c = .diff then s.readReg64 .x23 + (s.readReg64 .x26 <<< 5) else s.readReg64 .x27) ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26

theorem prepare_effect (c : Site) (s : State) : Prepared c s (runDecoded (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,subArgs_bytes,subArgsOps,mulArgs_bytes,mulArgsOps,batchArgs_bytes,batchArgsOps,diffArgs_bytes,diffArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

end Crypto.Kzg.QuotientInDomain.ARM64
