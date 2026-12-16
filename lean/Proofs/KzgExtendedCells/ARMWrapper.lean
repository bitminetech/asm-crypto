import Proofs.KzgExtendedCells.ARMCode
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.ARM64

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

def saved (s : State) : State :=
  ((((((enteredState s 96).writeReg64 .x19 (s.readReg64 .x1)).writeReg64 .x20 (s.readReg64 .x2)).writeReg64
    .x21 (s.readReg64 .x3)).writeReg64 .x9 (s.readReg64 .x1 + 131072#64)).writeReg64 .x10 16384).setPC (s.pc + 48#64)

theorem enter_effect (s : State) (save : SaveGrants s) :
    runDecoded enterCode s = saved s := by
  rw [enterCode, run_append, enter_code s 96 save.aligned save.saveAligned save.writes]
  simp (config := {decide := true}) [Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,saved, runDecoded, execute, mov, movz, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64, State.readReg64, State.setMem,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x20, Reg.x29, Reg.x19, Reg.x0, Reg.x1, Reg.xzr,
    Reg.x21, Reg.x9, Reg.x10, Reg.x2, Reg.x3, enteredState, BitVec.add_assoc]
  all_goals rfl

def stagedRoots (s : State) : State :=
  (((s.writeReg64 .x0 (s.readReg64 .x20)).writeReg64 .x1 (s.readReg64 .x20)).writeReg64
    .x0 (inputAddress (s.pc - 80#64) arm64RootsOrderDelta)).setPC (s.pc + 12#64)

def readyEncode (s : State) := ((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64
  .x1 (s.readReg64 .x21)).setPC (s.pc + 8#64)

def readyFft (s : State) : State :=
  ((((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
    (inputAddress (s.pc - 96#64) arm64ReversalOrderDelta)).writeReg64
    .x2 (s.readReg64 .x20)).writeReg64 .x3
    (inputAddress (s.pc - 96#64) arm64InverseDelta)).setPC (s.pc + 16#64)

def readyReversal (s : State) : State :=
  (((s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1
    (inputAddress (s.pc - 116#64) arm64ReversalOrderDelta)).writeReg64
    .x2 (inputAddress (s.pc - 116#64) arm64ReversalStrideDelta)).setPC (s.pc + 12#64)

theorem prepare_roots_effect (s : State) : runDecoded prepareRoots s = stagedRoots s := by
  simp [prepareRoots, stagedRoots, runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x19, Reg.x20, Reg.x21, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem prepare_encode_effect (s : State) : runDecoded prepareEncode s = readyEncode s := by
  simp [prepareEncode, readyEncode, runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x19, Reg.x20, Reg.x21, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem prepare_reversal_effect (s : State) : runDecoded prepareReversal s = readyReversal s := by
  simp [prepareReversal, readyReversal, runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x19, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

theorem prepare_fft_effect (s : State) : runDecoded prepareFft s = readyFft s := by
  simp [prepareFft, readyFft, runDecoded, execute, mov, inputPointer, inputAddress, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x20, Reg.x3, Reg.x19, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ExtendedCells.ARM64
