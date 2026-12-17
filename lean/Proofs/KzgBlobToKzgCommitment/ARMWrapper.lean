import Proofs.KzgBlobToKzgCommitment.ARMCode
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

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
  ((((s.writeReg64 .x23 (s.readReg64 .x21 + 8#64)).writeReg64 .x2 (s.readReg64 .x21 + 8#64)).writeReg64
    .x0 (s.readReg64 .x20)).writeReg64 .x1 (inputAddress (s.pc - 64#64) arm64CountDelta)).setPC (s.pc + 16#64)

theorem prepare_parse_effect (s : State) : runDecoded prepareParse s = parseReady s := by
  simp (config := {decide := true}) [prepareParse, parseReady, runDecoded, execute, mov, inputPointer, inputAddress,
    execInstWithSvc, execLogicalShift, Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x3, Reg.x20, Reg.x21, Reg.x21, Reg.x23, Reg.x23, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.BlobToKzgCommitment.ARM64
