import Proofs.BlsG2Uncompress.ARMInputCopy
import Proofs.BlsG2Add.ARMFillOne
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Reg Instr)
open Crypto.BlsG1Uncompress.ARM64 (copy_pairs_observations)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

def pointCopyArgs : List Instr := [addImm .x11 .sp 0, addImm .x12 .x20 0]
def pointCopy : List Instr := pointCopyArgs ++ (List.replicate 18 copyPair).flatten

theorem point_copy_shape : slice 0x218 0x2b0 = pointCopy := by decide +kernel

private theorem point_args (s : State) :
    CopyArguments s (runDecoded pointCopyArgs s) s.sp (s.readReg64 .x20) 8 := by
  constructor <;>
    simp (config := {decide := true}) [pointCopyArgs, runDecoded, addImm, pairSource, pairTarget,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem copy_point (s : State) (ready : CopyReady s s.sp (s.readReg64 .x20) 18) :
    CopyDone s (runDecoded (slice 0x218 0x2b0) s) s.sp (s.readReg64 .x20) 18 152 := by
  rw [point_copy_shape, pointCopy, run_append]
  exact copy_effect (point_args s) ready

inductive OneSite where
  | infinityX | infinityY | finiteZ

def OneSite.offset : OneSite → Nat
  | .infinityX => 0xb0
  | .infinityY => 0xe4
  | .finiteZ => 0x1e4

def OneSite.outputBase : OneSite → Reg
  | .infinityX | .infinityY => .x20
  | .finiteZ => .sp

def OneSite.outputOffset : OneSite → BitVec 12
  | .infinityX => 0
  | .infinityY => 96
  | .finiteZ => 192

def OneSite.dest (site : OneSite) (s : State) : Address :=
  s.readReg64 site.outputBase + site.outputOffset.zeroExtend 64

def OneSite.args (site : OneSite) : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneDelta - 56 - site.offset)),
   addImm .x11 .x11 56, addImm .x12 site.outputBase site.outputOffset]

def OneSite.code (site : OneSite) : List Instr := slice site.offset (site.offset + 36)

theorem one_shape (site : OneSite) : site.code = site.args ++ (List.replicate 3 copyPair).flatten := by
  cases site <;> decide +kernel

private theorem one_args (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    CopyArguments s (runDecoded site.args s) (base + BitVec.ofNat 64 arm64OneDelta) (site.dest s) 12 := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.args, OneSite.dest, OneSite.outputBase, OneSite.outputOffset,
      OneSite.offset, pairSource, pairTarget, runDecoded, addImm, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc, arm64OneDelta, pc]

theorem write_one (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (ready : CopyReady s (base + BitVec.ofNat 64 arm64OneDelta) (site.dest s) 3) :
    CopyDone s (runDecoded site.code s) (base + BitVec.ofNat 64 arm64OneDelta) (site.dest s) 3 36 := by
  rw [one_shape, run_append]
  exact copy_effect (one_args site base s pc) ready

def copyOneEvents (pc sp source output : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩] ++
    pairEventsSeries 3 (pc + 12#64) sp source output

private theorem one_args_observe (site : OneSite) (s : State) :
    decodedEvents site.args s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  cases site <;> simp (config := {decide := true}) [OneSite.args, OneSite.outputOffset, OneSite.outputBase,
    addImm, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

def pointCopyEvents (pc sp output : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 18 (pc + 8#64) sp sp output

private theorem point_args_observe (s : State) :
    decodedEvents pointCopyArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp (config := {decide := true}) [pointCopyArgs, addImm, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem point_observations (s : State) (ready : CopyReady s s.sp (s.readReg64 .x20) 18) :
    decodedEvents (slice 0x218 0x2b0) s = pointCopyEvents s.pc s.sp (s.readReg64 .x20) := by
  have shape : slice 0x218 0x2b0 = pointCopyArgs ++ pairCode 18 := point_copy_shape
  rw [shape, decodedEvents_append, point_args_observe, copy_pairs_observations (point_args s) ready]
  rfl

theorem one_observations (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (ready : CopyReady s (base + BitVec.ofNat 64 arm64OneDelta) (site.dest s) 3) :
    decodedEvents site.code s = copyOneEvents s.pc s.sp (base + BitVec.ofNat 64 arm64OneDelta) (site.dest s) := by
  have codeShape : site.code = site.args ++ pairCode 3 := one_shape site
  rw [codeShape, decodedEvents_append, one_args_observe, copy_pairs_observations (one_args site base s pc) ready]
  rfl

#print axioms point_copy_shape
#print axioms copy_point
#print axioms one_shape
#print axioms write_one
#print axioms point_observations
#print axioms one_observations

end Crypto.BlsG2Uncompress.ARM64
