import Proofs.BlsG2Uncompress.ARMInputCopy
import Proofs.BlsG2Add.ARMFillOne
import Proofs.BlsG1Neg.ARM64CopyTrace

import Proofs.BlsAggregate.ARMCapture
import Proofs.BlsAggregate.ARMFragments

namespace Crypto.BlsAggregate.ARM64

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

open Crypto.BlsAggregate.Image
open Crypto.Baseline (Address)
open Arm64 (State Reg Instr)
open Crypto.BlsG1Uncompress.ARM64 (copy_pairs_observations)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (pairCode pairEventsSeries)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

inductive OneSite where
  | infinityX | infinityY

def OneSite.offset : OneSite → Nat
  | .infinityX => 52
  | .infinityY => 104

def OneSite.outputBase : OneSite → Reg
  | .infinityX | .infinityY => .sp

def OneSite.outputOffset : OneSite → BitVec 12
  | .infinityX => 0
  | .infinityY => 96

def OneSite.dest (site : OneSite) (s : State) : Address :=
  s.readReg64 site.outputBase + site.outputOffset.zeroExtend 64

def OneSite.args (site : OneSite) : List Instr :=
  [.adr false .x11 (BitVec.ofNat 64 (arm64OneDelta.toNat - 56 - site.offset)),
   addImm .x11 .x11 56, addImm .x12 site.outputBase site.outputOffset]

def OneSite.code (site : OneSite) : List Instr := span (site.offset / 4) 9

theorem one_shape (site : OneSite) : site.code = site.args ++ (List.replicate 3 copyPair).flatten := by
  cases site <;> decide +kernel

private theorem one_args (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    CopyArguments s (runDecoded site.args s) (base + BitVec.ofNat 64 arm64OneDelta.toNat) (site.dest s) 12 := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.args, OneSite.dest, OneSite.outputBase, OneSite.outputOffset,
      OneSite.offset, pairSource, pairTarget, runDecoded, addImm, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc, arm64OneDelta, pc]

theorem write_one (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (ready : CopyReady s (base + BitVec.ofNat 64 arm64OneDelta.toNat) (site.dest s) 3) :
    CopyDone s (runDecoded site.code s) (base + BitVec.ofNat 64 arm64OneDelta.toNat) (site.dest s) 3 36 := by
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

theorem one_observations (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (ready : CopyReady s (base + BitVec.ofNat 64 arm64OneDelta.toNat) (site.dest s) 3) :
    decodedEvents site.code s = copyOneEvents s.pc s.sp (base + BitVec.ofNat 64 arm64OneDelta.toNat) (site.dest s) := by
  have codeShape : site.code = site.args ++ pairCode 3 := one_shape site
  rw [codeShape, decodedEvents_append, one_args_observe, copy_pairs_observations (one_args site base s pc) ready]
  rfl

#print axioms one_shape
#print axioms write_one
#print axioms one_observations

end Crypto.BlsAggregate.ARM64
