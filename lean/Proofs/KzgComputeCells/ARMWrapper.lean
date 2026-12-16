import Proofs.KzgComputeCells.ARMCode
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrFromU64.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def inputAddress (base : Word) (delta : Int) := base + BitVec.ofInt 64 delta

def parseReady (s : State) : State :=
  ((((s.writeReg64 .x22 (s.readReg64 .x20 + 8#64)).writeReg64 .x2 (s.readReg64 .x20 + 8#64)).writeReg64
    .x0 (s.readReg64 .x19)).writeReg64 .x1 (inputAddress (s.pc - 60#64) arm64CountDelta)).setPC (s.pc + 16#64)

def coeffReady (s : State) : State :=
  (((s.writeReg64 .x23 (s.readReg64 .x22 + 131072#64)).writeReg64
    .x0 (s.readReg64 .x22)).writeReg64 .x1 (s.readReg64 .x22 + 131072#64)).setPC (s.pc + 12#64)

def extendReady (s : State) : State :=
  ((((s.writeReg64 .x0 (s.readReg64 .x22)).writeReg64 .x1 (s.readReg64 .x23)).writeReg64
    .x2 (s.readReg64 .x23 + 262144#64)).writeReg64 .x3 (s.readReg64 .x21)).setPC (s.pc + 16#64)

theorem prepare_parse_effect (s : State) : runDecoded prepareParse s = parseReady s := by
  simp (config := {decide := true}) [prepareParse, parseReady, runDecoded, execute, mov, inputPointer, inputAddress,
    execInstWithSvc, execLogicalShift, Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x3, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem prepare_coeff_effect (s : State) : runDecoded prepareCoeff s = coeffReady s := by
  simp (config := {decide := true}) [prepareCoeff, coeffReady, runDecoded, execute, mov, inputPointer, inputAddress,
    execInstWithSvc, execLogicalShift, Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x3, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem prepare_extend_effect (s : State) : runDecoded prepareExtend s = extendReady s := by
  simp (config := {decide := true}) [prepareExtend, extendReady, runDecoded, execute, mov, inputPointer, inputAddress,
    execInstWithSvc, execLogicalShift, Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x3, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeCells.ARM64
