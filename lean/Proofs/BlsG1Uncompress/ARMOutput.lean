import Proofs.BlsG1Uncompress.ARMInvocation
import Proofs.BlsG2Add.ARMFillOne
import Proofs.BlsG1Neg.ARM64CopyTrace

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady CopyDone copy_effect)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairCode pairEventsSeries series_events)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (addImm run_append)

def pointCopyArgs : List Instr := [addImm .x11 .sp 0, addImm .x12 .x20 0]
def pointCopy : List Instr := pointCopyArgs ++ (List.replicate 9 copyPair).flatten

theorem point_copy_shape : slice 0x1c0 0x210 = pointCopy := by decide +kernel

private theorem point_args (s : State) :
    CopyArguments s (runDecoded pointCopyArgs s) s.sp (s.readReg64 .x20) 8 := by
  constructor <;>
    simp (config := {decide := true}) [pointCopyArgs, runDecoded, addImm, pairSource, pairTarget,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64,
      State.writeReg, State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc]

theorem copy_point (s : State) (ready : CopyReady s s.sp (s.readReg64 .x20) 9) :
    CopyDone s (runDecoded (slice 0x1c0 0x210) s) s.sp (s.readReg64 .x20) 9 80 := by
  rw [point_copy_shape, pointCopy, run_append]
  exact copy_effect (point_args s) ready

inductive OneSite where
  | infinityX | infinityY | finiteZ

def OneSite.offset : OneSite → Nat
  | .infinityX => 0x78
  | .infinityY => 0x9c
  | .finiteZ => 0x19c

def OneSite.outputBase : OneSite → Reg
  | .infinityX | .infinityY => .x20
  | .finiteZ => .sp

def OneSite.outputOffset : OneSite → BitVec 12
  | .infinityX => 0
  | .infinityY => 48
  | .finiteZ => 96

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
    CopyArguments s (runDecoded site.args s) (literalArea base .one).base (site.dest s) 12 := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [OneSite.args, OneSite.dest, OneSite.outputBase, OneSite.outputOffset,
      OneSite.offset, literalArea, pairSource, pairTarget, runDecoded, addImm, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc, arm64OneDelta, pc]

theorem write_one (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (ready : CopyReady s (literalArea base .one).base (site.dest s) 3) :
    CopyDone s (runDecoded site.code s) (literalArea base .one).base (site.dest s) 3 36 := by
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

theorem copy_pairs_observations {s placed : State} {source dest width : Address} {pairs : Nat}
    (args : CopyArguments s placed source dest width) (ready : CopyReady s source dest pairs) :
    decodedEvents (pairCode pairs) placed = pairEventsSeries pairs (s.pc + width) s.sp source dest := by
  have fits : WordGrants placed.mem (placed.readReg64 .x11) (placed.readReg64 .x12) (2 * pairs) := by
    have src : placed.readReg64 .x11 = source := args.source
    have dst : placed.readReg64 .x12 = dest := args.target
    change ∀ i < 2 * pairs, placed.mem.canRead (placed.readReg64 .x11 + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      placed.mem.canWrite (placed.readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true
    rw [args.memory, src, dst]
    exact fun i hi => ⟨ready.reads ⟨i, hi⟩, ready.writes ⟨i, hi⟩⟩
  rw [series_events pairs placed fits]
  change pairEventsSeries pairs placed.pc placed.sp (pairSource placed) (pairTarget placed) = _
  rw [args.pc, args.stack, args.source, args.target]

def pointCopyEvents (pc sp output : Address) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩] ++
    pairEventsSeries 9 (pc + 8#64) sp sp output

private theorem point_args_observe (s : State) :
    decodedEvents pointCopyArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp (config := {decide := true}) [pointCopyArgs, addImm, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem point_observations (s : State) (ready : CopyReady s s.sp (s.readReg64 .x20) 9) :
    decodedEvents (slice 0x1c0 0x210) s = pointCopyEvents s.pc s.sp (s.readReg64 .x20) := by
  have shape : slice 0x1c0 0x210 = pointCopyArgs ++ pairCode 9 := point_copy_shape
  rw [shape, decodedEvents_append, point_args_observe, copy_pairs_observations (point_args s) ready]
  rfl

theorem one_observations (site : OneSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (ready : CopyReady s (literalArea base .one).base (site.dest s) 3) :
    decodedEvents site.code s = copyOneEvents s.pc s.sp (literalArea base .one).base (site.dest s) := by
  have codeShape : site.code = site.args ++ pairCode 3 := one_shape site
  rw [codeShape, decodedEvents_append, one_args_observe, copy_pairs_observations (one_args site base s pc) ready]
  rfl

end Crypto.BlsG1Uncompress.ARM64
