import Proofs.KzgComputeChallenge.ARMPhases
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.ComputeChallenge.ARM64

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

def validateReady (s : State) : State :=
  (((s.writeReg64 .x24 (s.readReg64 .x23 + 131072#64)).writeReg64
    .x0 (s.readReg64 .x20)).writeReg64 .x1 (s.readReg64 .x23 + 131072#64)).setPC (s.pc + 12#64)

theorem prepare_validate_effect (s : State) : runDecoded prepareValidate s = validateReady s := by
  simp (config := {decide := true}) [prepareValidate, validateReady, runDecoded, execute, mov, inputPointer, inputAddress,
    execInstWithSvc, execLogicalShift, Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    evalLogical, shiftVal, shift64, State.writeReg, State.readReg, State.writeReg64,
    State.readReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
    Reg.x3, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, Reg.x24, Reg.xzr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals rfl

open Crypto.HMACSHA256 (regionSlice)

structure ValidateArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = validateBase base
  stack : u.sp = localStack s
  input : u.readReg64 .x0 = (buffers s n).commit.base
  point : u.readReg64 .x1 = (buffers s n).point.base

theorem send_validate {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 88#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r0 : u.readReg64 .x19 = (buffers s n).input.base)
    (comm : u.readReg64 .x20 = (buffers s n).commit.base)
    (r1 : u.readReg64 .x23 = (buffers s n).poly.base)
    (r2 : u.readReg64 .x22 = (buffers s n).output.base)
    : let v := runDecoded (prepareValidate ++ [validateCall]) u
      ValidateArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 104#64 ∧
      v.readReg64 .x19 = (buffers s n).input.base ∧
      v.readReg64 .x20 = (buffers s n).commit.base ∧
      v.readReg64 .x22 = (buffers s n).output.base ∧
      v.readReg64 .x24 = (buffers s n).point.base := by
  dsimp only
  rw [run_append,prepare_validate_effect u]
  have site : (validateReady u).pc = base + BitVec.ofNat 64 arm64ValidateCall := by
    change u.pc + 12#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,validateCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64ValidateCall + BitVec.ofInt 64
      (arm64ValidateDelta - arm64ValidateCall) = validateBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r0 comm r1 r2
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23] at r0 comm r1 r2
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.lr,live,validateReady,pc,stack,r0,comm,r1,r2,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.point,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc]
  all_goals rfl


end Crypto.Kzg.ComputeChallenge.ARM64
