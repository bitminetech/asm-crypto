import Proofs.BlsG1Uncompress.ARMOutput
import Proofs.ARM64.ImportedMemory

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

def copyNegArgs : List Instr := [addImm .x11 .sp 48, addImm .x12 .sp 144]
def copyNeg : List Instr := copyNegArgs ++ (List.replicate 3 copyPair).flatten

def negCopyDest (s : State) : Address := s.sp + 144

theorem neg_copy_shape : slice 0x170 0x190 = copyNeg := by decide +kernel

private theorem neg_copy_args (s : State) :
    CopyArguments s (runDecoded copyNegArgs s) ((s.sp + 48#64)) (negCopyDest s) 8 := by
  constructor <;>
    simp (config := {decide := true}) [copyNegArgs, negCopyDest, runDecoded, addImm, pairSource, pairTarget,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem copy_neg (s : State) (ready : CopyReady s ((s.sp + 48#64)) (negCopyDest s) 3) :
    CopyDone s (runDecoded (slice 0x170 0x190) s) ((s.sp + 48#64)) (negCopyDest s) 3 32 := by
  rw [neg_copy_shape, copyNeg, run_append]
  exact copy_effect (neg_copy_args s) ready

def copyNegEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 3 (pc + 8#64) sp (sp + 48#64) (sp + 144#64)

theorem neg_copy_events (s : State) (ready : CopyReady s ((s.sp + 48#64)) (negCopyDest s) 3) :
    decodedEvents (slice 0x170 0x190) s = copyNegEvents s.pc s.sp := by
  have codeShape : slice 0x170 0x190 = copyNegArgs ++ pairCode 3 := neg_copy_shape
  rw [codeShape, decodedEvents_append, copy_pairs_observations (neg_copy_args s) ready]
  simp [copyNegEvents, copyNegArgs, decodedEvents, instructionObservation, dataAccesses, negCopyDest,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]


end Crypto.BlsG1Uncompress.ARM64
