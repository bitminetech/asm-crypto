import Proofs.KzgValidateG1.ARMEntry
import Proofs.BlsG1Uncompress.ARMOutput
import Proofs.BlsG1Uncompress.ARMInfinityZero
import Proofs.BlsG1Uncompress.InfinityStoreValues

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State Instr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (pairCode)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)
open Crypto.BlsG1Uncompress.ARM64 (copyOneEvents copy_pairs_observations)
open Crypto.KzgValidateG1.Image (arm64OneDelta)

def oneAddress (base : Address) := base + BitVec.ofInt 64 arm64OneDelta

inductive InfinityCoordinate
  | x | y

def InfinityCoordinate.offset : InfinityCoordinate → Nat
  | .x => 116
  | .y => 152

def InfinityCoordinate.displacement : InfinityCoordinate → BitVec 12
  | .x => 0
  | .y => 48

def InfinityCoordinate.dest (coord : InfinityCoordinate) (s : State) : Address :=
  s.readReg64 .x20 + coord.displacement.zeroExtend 64

def InfinityCoordinate.args (coord : InfinityCoordinate) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - 56 - Int.ofNat coord.offset)),
   addImm .x11 .x11 56, addImm .x12 .x20 coord.displacement]

theorem one_args (coord : InfinityCoordinate) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 coord.offset) :
    CopyArguments s (runDecoded coord.args s) (oneAddress base) (coord.dest s) 12 := by
  cases coord <;> constructor <;>
    simp (config := {decide := true}) [InfinityCoordinate.args, InfinityCoordinate.dest,
      InfinityCoordinate.offset, InfinityCoordinate.displacement, oneAddress,
      pairSource, pairTarget, runDecoded, addImm, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc, arm64OneDelta, pc]

theorem copy_shape (coord : InfinityCoordinate) :
    copyOne coord.offset coord.displacement = coord.args ++ pairCode 3 := by
  cases coord <;> rfl

theorem copy_one_effect (coord : InfinityCoordinate) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 coord.offset)
    (ready : CopyReady s (oneAddress base) (coord.dest s) 3) :
    CopyDone s (runDecoded (copyOne coord.offset coord.displacement) s)
      (oneAddress base) (coord.dest s) 3 36 := by
  rw [copy_shape, run_append]
  exact copy_effect (one_args coord base s pc) ready

private theorem one_args_observe (coord : InfinityCoordinate) (s : State) :
    decodedEvents coord.args s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  cases coord <;> simp (config := {decide := true}) [InfinityCoordinate.args,
    InfinityCoordinate.displacement, addImm, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg,
    State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem copy_one_observations (coord : InfinityCoordinate) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 coord.offset)
    (ready : CopyReady s (oneAddress base) (coord.dest s) 3) :
    decodedEvents (copyOne coord.offset coord.displacement) s =
      copyOneEvents s.pc s.sp (oneAddress base) (coord.dest s) := by
  rw [copy_shape, decodedEvents_append, one_args_observe, copy_pairs_observations (one_args coord base s pc) ready]
  rfl

end Crypto.KzgValidateG1.ARM64
