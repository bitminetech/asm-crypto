import Proofs.KzgComputeKzgProof.ARMEntry
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.ComputeKzgProof.ARM64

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


def decodeReady (s : State) : State :=
  ((((s).writeReg64 .x26 (s.readReg64 .x25 + 131072#64)).writeReg64 .x0 (s.readReg64 .x21)).writeReg64 .x1 (s.readReg64 .x25 + 131072#64)).setPC (s.pc + 12#64)

theorem prepare_decode_effect (s : State) : runDecoded prepareDecode s = decodeReady s := by
  simp (config := {decide := true}) [prepareDecode,decodeReady,mov,execLogicalShift,evalLogical,shiftVal,shift64,runDecoded,execInstWithSvc,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,State.writeReg,State.readReg,
    State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl


def openingReady (s : State) : State :=
  (((((((s).writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.readReg64 .x25)).writeReg64 .x2 (s.readReg64 .x26)).writeReg64 .x3 (s.readReg64 .x26 + 208#64)).writeReg64 .x4 (s.readReg64 .x26 + 64#64)).writeReg64 .x5 (s.readReg64 .x26 + 32#64)).setPC (s.pc + 24#64)

theorem prepare_opening_effect (s : State) : runDecoded prepareOpening s = openingReady s := by
  simp (config := {decide := true}) [prepareOpening,openingReady,mov,execLogicalShift,evalLogical,shiftVal,shift64,runDecoded,execInstWithSvc,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,State.writeReg,State.readReg,
    State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl


def compressReady (s : State) : State :=
  (((s).writeReg64 .x0 (s.readReg64 .x26 + 64#64)).writeReg64 .x1 (s.readReg64 .x23)).setPC (s.pc + 8#64)

theorem prepare_compress_effect (s : State) : runDecoded prepareCompress s = compressReady s := by
  simp (config := {decide := true}) [prepareCompress,compressReady,mov,execLogicalShift,evalLogical,shiftVal,shift64,runDecoded,execInstWithSvc,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,State.writeReg,State.readReg,
    State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl


def encodeReady (s : State) : State :=
  (((s).writeReg64 .x0 (s.readReg64 .x26 + 32#64)).writeReg64 .x1 (s.readReg64 .x24)).setPC (s.pc + 8#64)

theorem prepare_encode_effect (s : State) : runDecoded prepareEncode s = encodeReady s := by
  simp (config := {decide := true}) [prepareEncode,encodeReady,mov,execLogicalShift,evalLogical,shiftVal,shift64,runDecoded,execInstWithSvc,
    Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,State.writeReg,State.readReg,
    State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals rfl



end Crypto.Kzg.ComputeKzgProof.ARM64
