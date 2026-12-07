import Proofs.SHA512Blocks.ARM64FinalHandoff
import Proofs.SHA512OneShot.ARM64FinalizeControl

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (seedCallCode)
open Crypto.SHA512OneShot.ARM64 (padBranch_effect)

def extraArgs := seedCallCode.take 2 ++ [staticCount (finalOffset + 100)]
def extraBranch : Arm64.Instr := .bl 136#64
def extraCall (s : Arm64.State) := runDecoded extraArgs s
def extraEntry (s : Arm64.State) := runDecoded [extraBranch] (extraCall s)

private theorem extraArgs_checked : checkStraightLine final 92 extraArgs = true := by decide +kernel

private theorem extraArgs_effect (s : Arm64.State) :
    (extraCall s).pc = s.pc + 12#64 ∧ (extraCall s).status = s.status ∧
      (extraCall s).sp = s.sp ∧ (extraCall s).mem = s.mem ∧
      (extraCall s).readReg64 .x0 = s.readReg64 .x19 ∧
      (extraCall s).readReg64 .x1 = s.readReg64 .x21 ∧
      (extraCall s).readReg64 .x2 = s.pc + 1788#64 := by
  simp (config := {decide := true}) [extraCall, extraArgs, seedCallCode, staticCount, finalOffset,
    countLiteralOffset, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.shiftVal,
    Arm64.shift64, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc]

structure ExtraEntryView (base : Word) (s t : Arm64.State) : Prop where
  target : t.pc = base + 240#64
  link : t.readReg64 .lr = base + 108#64
  stack : t.sp = s.sp
  status : t.status = s.status
  memory : t.mem = s.mem
  context : t.readReg64 .x0 = s.readReg64 .x19
  data : t.readReg64 .x1 = s.readReg64 .x21
  countPointer : t.readReg64 .x2 = base + 1880#64

theorem extraEntry_effect {base : Word} (s : Arm64.State) (pc : s.pc = base + 92#64) :
    ExtraEntryView base s (extraEntry s) := by
  obtain ⟨position, status, stack, memory, context, data, countPointer⟩ := extraArgs_effect s
  have jump := branch_effect (extraCall s) 136#64
  refine ⟨?_, ?_, jump.frame.trans stack, jump.status.trans status, jump.memory.trans memory,
    jump.hash.trans context, jump.data.trans data, ?_⟩
  · rw [show (extraEntry s).pc = _ from jump.target, position, pc]
    simp only [BitVec.add_assoc]; rfl
  · rw [show (extraEntry s).readReg64 .lr = _ from jump.link, position, pc]
    simp only [BitVec.add_assoc]; rfl
  · rw [show (extraEntry s).readReg64 .x2 = _ from jump.countPointer, countPointer, pc]
    simp only [BitVec.add_assoc]; rfl

theorem extraEntry_replays {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 92#64) (live : s.status = .Running) (code : (final base).CodeLoaded s.mem) :
    ∃ e, Replay (final base) s (extraArgs ++ [extraBranch]) e (extraEntry s) := by
  have args := extraArgs_effect s
  have site : (extraCall s).pc = base + 104#64 := by rw [args.1, pc, BitVec.add_assoc]; rfl
  have ready := args.2.1.trans live
  obtain ⟨_, front⟩ := fragment_replay extraArgs_checked pc code ready
  have jump := checked_branch (off := 104) (by decide) site final_calls.1
    (front.keeps_code (checkStraightLine_permitted extraArgs_checked) code) ready
  exact ⟨_, front.append jump⟩

end Crypto.SHA512Blocks.ARM64.Caller
