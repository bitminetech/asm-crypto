import Proofs.KzgG1Fft.ARMOperations
import Proofs.KzgG1Fft.Site
import Proofs.KzgBatchInverse.ARMLocate

namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Kzg.G1Fft.Image
set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6400000
open Arm64 Crypto.ARM64.Imported

def site : Site → Nat
  | .canonical => 104
  | .mul => 132
  | .neg => 144
  | .diff => 160
  | .sum => 176

def startPC : Site → Nat
  | .canonical => 104
  | .mul => 108
  | .neg => 136
  | .diff => 148
  | .sum => 164

def argSize : Site → Nat
  | .canonical => 0
  | .mul => 24
  | .neg => 8
  | .diff => 12
  | .sum => 12

def delta : Site → Int
  | .canonical => arm64CanonicalDelta
  | .mul => arm64MulDelta
  | .neg => arm64NegDelta
  | .diff => arm64AddDelta
  | .sum => arm64AddDelta

def arguments : Site → List Instr
  | .canonical => []
  | .mul => productArgs
  | .neg => negArgs
  | .diff => diffArgs
  | .sum => sumArgs

def callCode : Site → List Instr
  | .canonical => canonicalCall
  | .mul => productCall
  | .neg => negCall
  | .diff => diffCall
  | .sum => sumCall

theorem call_bytes (c : Site) :
    callCode c = [callAt (site c) (delta c)] := by
  cases c <;> decide +kernel

def first (s : State) : Site → BitVec 64
  | .canonical => s.readReg64 .x0
  | .mul => s.readReg64 .x27 * 144#64 + s.readReg64 .x19
  | .neg => s.readReg64 .x22
  | .diff => s.readReg64 .x26
  | .sum => s.readReg64 .x26

def second (s : State) : Site → BitVec 64
  | .canonical => s.readReg64 .x1
  | .mul => s.readReg64 .x22 + 288#64
  | .neg => s.readReg64 .x22 + 144#64
  | .diff => s.readReg64 .x22 + 144#64
  | .sum => s.readReg64 .x22

def third (s : State) : Site → BitVec 64
  | .canonical => s.readReg64 .x2
  | .mul => s.readReg64 .x22
  | .neg => s.readReg64 .x2
  | .diff => s.readReg64 .x27
  | .sum => s.readReg64 .x22 + 144#64

def Prepared (c : Site) (s t : State) : Prop :=
  t.readReg64 .x0 = first s c ∧ t.readReg64 .x1 = second s c ∧ t.readReg64 .x2 = third s c ∧
  t.status = s.status ∧ t.pc = s.pc + BitVec.ofNat 64 (argSize c) ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
  t.readReg64 .x27 = (if c = .mul then s.readReg64 .x27 * 144#64 + s.readReg64 .x19 else s.readReg64 .x27) ∧
  t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
  t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
  t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 ∧
  t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = (if c = .mul then s.readReg64 .x26 * 144#64 + s.readReg64 .x19 else s.readReg64 .x26)

theorem prepare_effect (c : Site) (s : State) : Prepared c s (runDecoded (arguments c) s) := by
  cases c <;> simp (config := {decide := true}) [Prepared,first,second,third,argSize,
    arguments,productArgs_bytes,productArgsOps,negArgs_bytes,negArgsOps,diffArgs_bytes,diffArgsOps,sumArgs_bytes,sumArgsOps,
    runDecoded,execInstWithSvc,execAddSubImm,execAddSubShift,execDataProc3,execMoveWide,execLogicalShift,evalLogical,evalAddSub,
    addWithCarry64_add,shiftVal,shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.setPC,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals simp only [BitVec.add_comm,and_self]

end Crypto.Kzg.G1Fft.ARM64
