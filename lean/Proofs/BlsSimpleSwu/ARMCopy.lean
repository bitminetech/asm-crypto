import Proofs.BlsSimpleSwu.ARMArguments
import Proofs.BlsG1Uncompress.ARMOutput
import Proofs.BlsG2Add.ARMFillOne
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State Reg Instr)
open Crypto.BlsG1Uncompress.ARM64 (copy_pairs_observations)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

def copyCandidateArgs : List Instr := [addImm .x11 .sp 288, addImm .x12 .sp 480]
def copyCandidate : List Instr := copyCandidateArgs ++ (List.replicate 6 copyPair).flatten

theorem candidate_copy_shape : slice 328 384 = copyCandidate := by decide +kernel

private theorem candidate_args (s : State) :
    CopyArguments s (runDecoded copyCandidateArgs s) (s.sp + 288) (s.sp + 480) 8 := by
  constructor <;>
    simp (config := {decide := true}) [copyCandidateArgs, runDecoded, addImm, pairSource, pairTarget,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem copy_candidate (s : State) (ready : CopyReady s (s.sp + 288) (s.sp + 480) 6) :
    CopyDone s (runDecoded (slice 328 384) s) (s.sp + 288) (s.sp + 480) 6 56 := by
  rw [candidate_copy_shape, copyCandidate, run_append]
  exact copy_effect (candidate_args s) ready

def copyCandidateEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 6 (pc + 8#64) sp (sp + 288#64) (sp + 480#64)

theorem candidate_copy_events (s : State) (ready : CopyReady s (s.sp + 288) (s.sp + 480) 6) :
    decodedEvents (slice 328 384) s = copyCandidateEvents s.pc s.sp := by
  have codeShape : slice 328 384 = copyCandidateArgs ++ pairCode 6 := candidate_copy_shape
  rw [codeShape, decodedEvents_append, copy_pairs_observations (candidate_args s) ready]
  simp [copyCandidateEvents, copyCandidateArgs, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

def pointCopyArgs : List Instr := [addImm .x11 .sp 480, addImm .x12 .x19 0]
def pointCopy : List Instr := pointCopyArgs ++ (List.replicate 12 copyPair).flatten

theorem point_copy_shape : slice 480 584 = pointCopy := by decide +kernel

private theorem point_args (s : State) :
    CopyArguments s (runDecoded pointCopyArgs s) (s.sp + 480) (s.readReg64 .x19) 8 := by
  constructor <;>
    simp (config := {decide := true}) [pointCopyArgs, runDecoded, addImm, pairSource, pairTarget,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem copy_point (s : State) (ready : CopyReady s (s.sp + 480) (s.readReg64 .x19) 12) :
    CopyDone s (runDecoded (slice 480 584) s) (s.sp + 480) (s.readReg64 .x19) 12 104 := by
  rw [point_copy_shape, pointCopy, run_append]
  exact copy_effect (point_args s) ready

def pointCopyEvents (pc sp output : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 12 (pc + 8#64) sp (sp + 480) output

private theorem point_args_observe (s : State) :
    decodedEvents pointCopyArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp (config := {decide := true}) [pointCopyArgs, addImm, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem point_observations (s : State) (ready : CopyReady s (s.sp + 480) (s.readReg64 .x19) 12) :
    decodedEvents (slice 480 584) s = pointCopyEvents s.pc s.sp (s.readReg64 .x19) := by
  have shape : slice 480 584 = pointCopyArgs ++ pairCode 12 := point_copy_shape
  rw [shape, decodedEvents_append, point_args_observe, copy_pairs_observations (point_args s) ready]
  rfl

#print axioms candidate_copy_shape
#print axioms copy_candidate
#print axioms candidate_copy_events
#print axioms point_copy_shape
#print axioms copy_point
#print axioms point_observations

end Crypto.BlsSimpleSwu.ARM64
