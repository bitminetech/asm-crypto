import Models.Ed25519PublicKeyEntryImage
import Proofs.Ed25519PublicKey.ARM64LinkedBranch
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave routineImage checkStraightLine decodeAt)

def program := routineImage EntryImage.ARM64.instructions

def save := callerEnter 192#12
def restore := callerLeave 192#12

def expandSetup : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0, .nop, .addSubImm .W64 .ADD .x1 .sp 0#12 false]

def mulSetup : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false, .adr false .x1 6108#64,
    .addSubImm .W64 .ADD .x2 .sp 64#12 false]

def encodeSetup : List Instr :=
  [.logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0, .addSubImm .W64 .ADD .x0 .sp 64#12 false]

def statusCode : List Instr := [.moveWide .W64 .MOVZ .x0 0#16 0]

theorem entry_decodes :
    checkStraightLine program 0 save = true ∧
    decodeAt program 32 = expandSetup[0]? ∧
    decodeAt program 36 = expandSetup[1]? ∧
    decodeAt program 40 = expandSetup[2]? ∧
    decodeAt program 44 = some (.bl (832#64 - 44#64)) ∧
    checkStraightLine program 48 mulSetup = true ∧
    decodeAt program 60 = some (.bl (2384#64 - 60#64)) ∧
    checkStraightLine program 64 encodeSetup = true ∧
    decodeAt program 72 = some (.bl (3792#64 - 72#64)) ∧
    checkStraightLine program 76 statusCode = true ∧
    checkStraightLine program 80 restore = true := by decide +kernel

theorem expandSetup_effect (s : State) :
    let t := runDecoded expandSetup s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.sp ∧
      t.readReg64 .x19 = s.readReg64 .x1 ∧ t.sp = s.sp ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [expandSetup, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add]

theorem mulSetup_effect (s : State) :
    let t := runDecoded mulSetup s
    t.readReg64 .x0 = s.sp ∧ t.readReg64 .x1 = s.pc + 6112#64 ∧
      t.readReg64 .x2 = s.sp + 64#64 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.readReg64 .x19 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [mulSetup, runDecoded, execInstWithSvc, evalAddSub,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem encodeSetup_effect (s : State) :
    let t := runDecoded encodeSetup s
    t.readReg64 .x0 = s.sp + 64#64 ∧ t.readReg64 .x1 = s.readReg64 .x19 ∧
      t.sp = s.sp ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [encodeSetup, runDecoded, execInstWithSvc,
    execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, addWithCarry64_add]

end Crypto.Ed25519.PublicKey.ARM64.Qualified
