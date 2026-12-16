import Proofs.KzgFft.ARMOperations
import Proofs.KzgFft.Operands
import Proofs.KzgBatchInverse.ARMLocate

namespace Crypto.Kzg.Fft.ARM64
open Crypto.Kzg.Fft.Image
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6400000
open Arm64 Crypto.ARM64.Imported

def site : Field → Nat
  | .mul => 148
  | .sub => 164
  | .add => 180
  | .double => 276
  | .scale => 296

def startPC : Field → Nat
  | .mul => 136
  | .sub => 152
  | .add => 168
  | .double => 264
  | .scale => 284

def argSize : Field → Nat
  | .mul => 12
  | .sub => 12
  | .add => 12
  | .double => 12
  | .scale => 12

def delta : Field → Int
  | .mul => arm64MulDelta
  | .sub => arm64SubDelta
  | .add => arm64AddDelta
  | .double => arm64AddDelta
  | .scale => arm64MulDelta

def arguments : Field → List Instr
  | .mul => productArgs
  | .sub => diffArgs
  | .add => sumArgs
  | .double => doubleArgs
  | .scale => scaleArgs

def callCode : Field → List Instr
  | .mul => productCall
  | .sub => diffCall
  | .add => sumCall
  | .double => doubleCall
  | .scale => scaleCall

theorem call_bytes (c : Field) :
    callCode c = [callAt (site c) (delta c)] := by
  cases c <;> decide +kernel

def first (s : State) : Field → BitVec 64
  | .mul => s.readReg64 .x19 + (s.readReg64 .x27 <<< 5)
  | .sub => s.readReg64 .x19 + (s.readReg64 .x26 <<< 5)
  | .add => s.readReg64 .x19 + (s.readReg64 .x26 <<< 5)
  | .double => s.sp
  | .scale => s.readReg64 .x19 + (s.readReg64 .x25 <<< 5)

def second (s : State) : Field → BitVec 64
  | .mul => s.readReg64 .x21 + (s.readReg64 .x12 <<< 5)
  | .sub => s.sp
  | .add => s.sp
  | .double => s.sp
  | .scale => s.sp + 32#64

def third (s : State) : Field → BitVec 64
  | .mul => s.sp
  | .sub => s.readReg64 .x19 + (s.readReg64 .x27 <<< 5)
  | .add => s.sp + 32#64
  | .double => s.sp + 32#64
  | .scale => s.sp

def Prepared (c : Field) (s t : State) : Prop :=
  t.readReg64 .x0 = first s c ∧ t.readReg64 .x1 = second s c ∧ t.readReg64 .x2 = third s c ∧
  t.status = s.status ∧ t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
  t.readReg64 .x27 = s.readReg64 .x27 ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26

theorem prepare_effect (c : Field) (s : State) : Prepared c s (runDecoded (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,productArgs_bytes,productArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,doubleArgs_bytes,doubleArgsOps,scaleArgs_bytes,scaleArgsOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execLogicalShift,evalLogical,evalAddSub,
    addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

end Crypto.Kzg.Fft.ARM64
