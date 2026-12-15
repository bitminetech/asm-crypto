import Proofs.KzgBatchInverse.ARMStep
import Proofs.KzgBatchInverse.Site

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Kzg.BatchInverse.Image
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000

open Arm64 Crypto.ARM64.Imported
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

def site : Site → Nat
  | .forward => 160
  | .invert => 196
  | .output => 284
  | .suffix => 316

def startPC : Site → Nat
  | .forward => 148
  | .invert => 188
  | .output => 272
  | .suffix => 304

def argSize : Site → Nat
  | .forward => 12
  | .invert => 8
  | .output => 12
  | .suffix => 12

def delta (c : Site) := match c with
  | .invert => arm64InverseDelta
  | _ => arm64MulDelta

def callCode : Site → List Instr
  | .forward => forwardCall
  | .invert => inverseCall
  | .output => outputCall
  | .suffix => suffixCall

def arguments : Site → List Instr
  | .forward => forwardArgs
  | .invert => inverseArgs
  | .output => outputArgs
  | .suffix => suffixArgs

def argCode : Site → List Instr
  | .forward => [.addSubImm .W64 .ADD .x0 .sp 0 false,
      .addSubImm .W64 .ADD .x1 .x23 0 false,
      .addSubImm .W64 .ADD .x2 .sp 32 false]
  | .invert => [.addSubImm .W64 .ADD .x0 .sp 0 false,
      .addSubImm .W64 .ADD .x1 .sp 32 false]
  | .output => [.addSubImm .W64 .ADD .x0 .x24 0 false,
      .addSubImm .W64 .ADD .x1 .sp 32 false,
      .addSubImm .W64 .ADD .x2 .sp 0 false]
  | .suffix => [.addSubImm .W64 .ADD .x0 .sp 32 false,
      .addSubImm .W64 .ADD .x1 .x23 0 false,
      .addSubImm .W64 .ADD .x2 .sp 0 false]

theorem arg_bytes (c : Site) : arguments c = argCode c := by cases c <;> decide +kernel

theorem call_bytes (c : Site) :
    callCode c = [callAt (site c) (delta c)] := by
  cases c <;> decide +kernel

def prepared (c : Site) (s : State) :=
  let t := (s.writeReg64 .x0 (c.first s.sp (s.readReg64 .x24))).writeReg64 .x1
    (c.second s.sp (s.readReg64 .x23))
  let u := match c with | .invert => t | _ => t.writeReg64 .x2 (c.third s.sp (s.readReg64 .x2))
  u.setPC (s.pc + BitVec.ofNat 64 (argSize c))

theorem prepare_effect (c : Site) (s : State) : runDecoded (arguments c) s = prepared c s := by
  rw [arg_bytes]
  cases c <;> simp (config := {decide := true}) [prepared,Site.first,Site.second,Site.third,argCode,
    argSize,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.ARM64
