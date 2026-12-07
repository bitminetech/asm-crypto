import Proofs.BlsPsi.ARMCoordinateSetup
import Proofs.BlsPsi2.ARMZeroStore

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move pairSource pairTarget)

def oneArgs : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-264)),addImm .x11 .x11 56,addImm .x12 .sp 192]

def oneReady (s : State) := runDecoded oneArgs s

theorem one_arguments {base : Address} (s : State) (pc : s.pc = base+264#64) :
    PureArguments s (oneReady s) 12#64 ∧
    pairSource (oneReady s) = (oneArea base).base ∧ pairTarget (oneReady s) = s.sp+192#64 := by
  have shape : oneReady s = execute (addImm .x12 .sp 192)
      (execute (addImm .x11 .x11 56)
        (execute (.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-264))) s)) := rfl
  rw [shape,add_arg,add_arg]
  constructor
  · constructor <;> simp (config := {decide := true}) [execute,execInstWithSvc,State.setPC,
      State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc] <;> rfl
  · simp (config := {decide := true}) [execute,execInstWithSvc,pairSource,pairTarget,oneArea,childBase,
      State.setPC,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,pc]
    all_goals rfl

def zeroArg : Instr := addImm .x12 .sp 240

def zeroReady (s : State) := execute zeroArg s

theorem zero_arguments (s : State) :
    PureArguments s (zeroReady s) 4#64 ∧ pairTarget (zeroReady s) = s.sp+240#64 := by
  rw [zeroReady,zeroArg,add_arg]
  constructor
  · constructor <;> simp (config := {decide := true}) [State.readReg64,State.writeReg64,
      State.advancePC,RegFile.read,RegFile.write] <;> rfl
  · simp (config := {decide := true}) [pairTarget,State.readReg64,State.writeReg64,
      State.advancePC,RegFile.read,RegFile.write]

theorem normalize_fragments : normalizeCandidate =
    ((oneArgs ++ (List.replicate 3 copyPair).flatten) ++ [zeroArg]) ++
      List.replicate 3 Crypto.BlsPsi2.ARM64.zeroPair := rfl

def selectReady (s : State) := runDecoded selectArgs s

structure SelectArguments (s t : State) : Prop where
  pc : t.pc = s.pc+16#64
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  source : t.readReg64 .x13 = s.readReg64 .x20
  candidate : t.readReg64 .x14 = s.sp
  result : t.readReg64 .x16 = s.readReg64 .x19
  counter : t.readReg64 .x15 = 18#64
  mask : t.readReg64 .x22 = s.readReg64 .x22

theorem select_arguments (s : State) : SelectArguments s (selectReady s) := by
  constructor <;>
    simp (config := {decide := true}) [selectReady,selectArgs,runDecoded,execute,execInstWithSvc,
      addImm,move,execAddSubImm,evalAddSub,execLogicalShift,execMoveWide,evalLogical,shiftVal,shift64,
      State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.read,
      RegFile.write,BitVec.add_assoc,addWithCarry64_add] <;> rfl

end Crypto.BlsPsi.ARM64
