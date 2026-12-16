import Proofs.KzgEvaluate.ARMLatch
import Proofs.KzgEvaluate.Site
import Proofs.KzgBatchInverse.ARMLocate

namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Kzg.Evaluate.Image
set_option maxRecDepth 22000
set_option maxHeartbeats 6400000
open Arm64 Crypto.ARM64.Imported

def site : Site → Nat
  | .sub => 200
  | .batch => 228
  | .scale => 260
  | .weight => 276
  | .add => 292
  | .power => 356
  | .minus => 372
  | .factor => 388
  | .finish => 416

def startPC : Site → Nat
  | .sub => 188
  | .batch => 216
  | .scale => 248
  | .weight => 264
  | .add => 280
  | .power => 344
  | .minus => 360
  | .factor => 376
  | .finish => 404

def argSize : Site → Nat
  | .sub => 12
  | .batch => 12
  | .scale => 12
  | .weight => 12
  | .add => 12
  | .power => 12
  | .minus => 12
  | .factor => 12
  | .finish => 12

def delta : Site → Int
  | .sub => arm64SubDelta
  | .batch => arm64BatchDelta
  | .scale => arm64MulDelta
  | .weight => arm64MulDelta
  | .add => arm64AddDelta
  | .power => arm64PowerDelta
  | .minus => arm64SubDelta
  | .factor => arm64MulDelta
  | .finish => arm64MulDelta

def arguments : Site → List Instr
  | .sub => subArgs
  | .batch => batchArgs
  | .scale => scaleArgs
  | .weight => weightArgs
  | .add => addArgs
  | .power => powerArgs
  | .minus => minusArgs
  | .factor => factorArgs
  | .finish => finishArgs

def callCode : Site → List Instr
  | .sub => subCall
  | .batch => batchCall
  | .scale => scaleCall
  | .weight => weightCall
  | .add => addCall
  | .power => powerCall
  | .minus => minusCall
  | .factor => factorCall
  | .finish => finishCall

theorem call_bytes (c : Site) :
    callCode c = [callAt (site c) (delta c)] := by
  cases c <;> decide +kernel

def first (s : State) : Site → BitVec 64
  | .sub => s.readReg64 .x21
  | .batch => s.readReg64 .x23
  | .scale => s.readReg64 .x20 + (s.readReg64 .x25 <<< 5)
  | .weight => s.sp
  | .add => s.readReg64 .x19
  | .power => s.readReg64 .x21
  | .minus => s.sp
  | .factor => s.readReg64 .x19
  | .finish => s.sp

def second (s : State) : Site → BitVec 64
  | .sub => s.readReg64 .x22 + (s.readReg64 .x25 <<< 5)
  | .batch => s.pc + 10008#64
  | .scale => s.readReg64 .x22 + (s.readReg64 .x25 <<< 5)
  | .weight => s.readReg64 .x24 + (s.readReg64 .x25 <<< 5)
  | .add => s.sp + 32#64
  | .power => s.sp + 32#64
  | .minus => s.readReg64 .x22
  | .factor => s.sp + 32#64
  | .finish => s.sp + 32#64

def third (s : State) : Site → BitVec 64
  | .sub => s.readReg64 .x23 + (s.readReg64 .x25 <<< 5)
  | .batch => s.readReg64 .x24
  | .scale => s.sp
  | .weight => s.sp + 32#64
  | .add => s.sp
  | .power => s.sp
  | .minus => s.sp + 32#64
  | .factor => s.sp
  | .finish => s.readReg64 .x19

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
    arguments,subArgs_bytes,subArgsOps,batchArgs_bytes,batchArgsOps,scaleArgs_bytes,scaleArgsOps,weightArgs_bytes,weightArgsOps,addArgs_bytes,addArgsOps,powerArgs_bytes,powerArgsOps,minusArgs_bytes,minusArgsOps,factorArgs_bytes,factorArgsOps,finishArgs_bytes,finishArgsOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

end Crypto.Kzg.Evaluate.ARM64
