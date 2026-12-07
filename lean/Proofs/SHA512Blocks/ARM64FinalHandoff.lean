import Proofs.SHA512Blocks.ARM64CallerHandoff
import Proofs.SHA512Block.ARM64SeedFinalPrepare
import Proofs.SHA512Block.ARM64FinalCodeReplay

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

def shortArgs : List Arm64.Instr :=
  seedCallCode.take 2 ++ [staticCount (finalOffset + 160)]

def shortBranch : Arm64.Instr :=
  .bl (BitVec.ofNat 64 (blocksOffset - (finalOffset + 164)))

def shortCall (s : Arm64.State) := runDecoded shortArgs s

def shortEntry (s : Arm64.State) := runDecoded [shortBranch] (shortCall s)

theorem shortArgs_checked : checkStraightLine final 152 shortArgs = true := by
  decide +kernel

private theorem shortArgs_effect (s : Arm64.State) :
    (shortCall s).pc = s.pc + 12#64 ∧ (shortCall s).status = s.status ∧
      (shortCall s).sp = s.sp ∧ (shortCall s).mem = s.mem ∧
      (shortCall s).readReg64 .x0 = s.readReg64 .x19 ∧
      (shortCall s).readReg64 .x1 = s.readReg64 .x21 ∧
      (shortCall s).readReg64 .x2 = s.pc + 1728#64 := by
  simp (config := {decide := true}) [shortCall, shortArgs, seedCallCode, staticCount, finalOffset,
    countLiteralOffset, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.shiftVal,
    Arm64.shift64, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, BitVec.add_assoc]

structure ShortEntryView (base : Word) (s t : Arm64.State) : Prop where
  target : t.pc = base + BitVec.ofNat 64 (blocksOffset - finalOffset)
  link : t.readReg64 .lr = base + 168#64
  stack : t.sp = s.sp
  status : t.status = s.status
  memory : t.mem = s.mem
  context : t.readReg64 .x0 = s.readReg64 .x19
  data : t.readReg64 .x1 = s.readReg64 .x21
  countPointer : t.readReg64 .x2 = base + BitVec.ofNat 64 (countLiteralOffset - finalOffset)

theorem shortEntry_effect {base : Word} (s : Arm64.State) (pc : s.pc = base + 152#64) :
    ShortEntryView base s (shortEntry s) := by
  obtain ⟨position, status, stack, memory, context, data, countPointer⟩ := shortArgs_effect s
  have jump := branch_effect (shortCall s) (BitVec.ofNat 64 (blocksOffset - (finalOffset + 164)))
  refine ⟨?_, ?_, jump.frame.trans stack, jump.status.trans status, jump.memory.trans memory,
    jump.hash.trans context, jump.data.trans data, ?_⟩
  · rw [show (shortEntry s).pc = _ from jump.target, position, pc]
    simp only [BitVec.add_assoc]; rfl
  · rw [show (shortEntry s).readReg64 .lr = _ from jump.link, position, pc]
    simp only [BitVec.add_assoc]; rfl
  · rw [show (shortEntry s).readReg64 .x2 = _ from jump.countPointer, countPointer, pc]
    simp only [BitVec.add_assoc]; rfl

theorem shortEntry_replay {base : Word} {s : Arm64.State}
    (pc : s.pc = base + 152#64) (live : s.status = .Running) (code : (final base).CodeLoaded s.mem) :
    ∃ trace, Replay (final base) s shortArgs trace (shortCall s) ∧
      Replay (final base) (shortCall s) [shortBranch]
        [instructionObservation shortBranch (shortCall s)] (shortEntry s) := by
  obtain ⟨position, status, _, memory, _⟩ := shortArgs_effect s
  have atCall : (shortCall s).pc = base + 164#64 := by
    rw [position, pc, BitVec.add_assoc]
    rfl
  have ready := status.trans live
  obtain ⟨trace, front⟩ := fragment_replay shortArgs_checked pc code ready
  refine ⟨trace, front, checked_branch (off := 164) (by decide) atCall final_calls.2 ?_ ready⟩
  rw [memory]
  exact code

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.final

private theorem replayChecks : FinalCode bytes := by
  constructor <;> decide +kernel

private theorem markerCode_checked : checkStraightLine final 40 seedMarkerCode = true := by decide +kernel
private theorem lengthCode_checked : checkStraightLine final 128 seedLengthCode = true := by decide +kernel
private theorem skipCode_checked : checkStraightLine final 80 seedSkipCode = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem padded_replays (base : Word) (s : Arm64.State) (inv : SeedPadPlacement s)
    (pc : s.pc = base + 40#64) (loaded : (final base).CodeLoaded s.mem)
    (running : s.status = .Running) : FinalReplay bytes base s (finalPadLength s) ∧ (finalPadLength s).pc = base + 152#64 := by
  have marker := seedMarker_effect s inv.marker
  have start := FinalReplay.fragment markerCode_checked pc loaded (marker.status.trans running)
  have zeroPC : (markerRun s).pc = base + 60#64 := by
    rw [show (markerRun s).pc = _ from marker.pc, pc, BitVec.add_assoc]
    rfl
  have padded := FinalReplay.zeroSeedBuffer_replays replayChecks base (markerRun s) zeroPC (start.keepCode loaded)
    (marker.status.trans running) marker.cursor inv.zero
  have through := start.trans padded.1
  have control := padControl s inv
  have skip := seedSkip_effect (finalPadRun s) control.count
  have short := FinalReplay.fragment skipCode_checked padded.2 (through.keepCode loaded)
    (skip.status.trans (control.live.trans running))
  have throughSkip := through.trans short
  have lengthPC : (finalPadSkipped s).pc = base + 128#64 := by
    rw [show (finalPadSkipped s).pc = _ from skip.pc, show (finalPadRun s).pc = _ from padded.2, BitVec.add_assoc]
    rfl
  have value := seedLength_effect (finalPadSkipped s) inv.length
  have status : (finalPadLength s).status = .Running := value.status.trans (skip.status.trans (control.live.trans running))
  have length := FinalReplay.fragment lengthCode_checked lengthPC (throughSkip.keepCode loaded) status
  refine ⟨throughSkip.trans length, ?_⟩
  rw [show (finalPadLength s).pc = _ from value.pc, lengthPC, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem padded_short_compression (base : Word) (s : Arm64.State)
    (inv : SeedPadPlacement s)
    (pc : s.pc = base + 40#64) (live : s.status = .Running)
    (code : (final base).CodeLoaded s.mem)
    (admitted : Subcall (shortEntry (finalPadLength s)) 1#64) :
    ∃ (startOps : List Arm64.Instr) (startTrace : List InstructionObservation)
      (argTrace : List InstructionObservation),
      Replay (final base) s startOps startTrace (finalPadLength s) ∧
      startOps.all Crypto.Poly1305.ARM64.localInstruction = true ∧
      Replay (final base) (finalPadLength s) shortArgs argTrace (shortCall (finalPadLength s)) ∧
      Replay (final base) (shortCall (finalPadLength s)) [shortBranch]
        [instructionObservation shortBranch (shortCall (finalPadLength s))]
        (shortEntry (finalPadLength s)) ∧
      CompressionResult (shortEntry (finalPadLength s)) (returned (shortEntry (finalPadLength s)) 1)
        (argumentBlocks (snapshot (shortEntry (finalPadLength s)) 1#64)) := by
  obtain ⟨paddingPath, pos⟩ := padded_replays base s inv pc code live
  have finalCode := paddingPath.keepCode code
  obtain ⟨ops, events, replay, forms⟩ := paddingPath
  obtain ⟨argTrace, arguments, jump⟩ := shortEntry_replay pos replay.done_running finalCode
  exact ⟨ops, events, argTrace, replay, forms, arguments, jump, admitted.result⟩

def digestReset : List Arm64.Instr := [.moveWide .W64 .MOVZ .x10 0#16 0]

def shortReturned (s : Arm64.State) := returned (shortEntry s) 1

def digestStart (s : Arm64.State) := runDecoded digestReset (shortReturned s)

private theorem digestReset_checked : checkStraightLine final 168 digestReset = true := by decide +kernel

private theorem digestReset_live (s : Arm64.State) :
    (runDecoded digestReset s).status = s.status := rfl

private theorem digestReset_pc (s : Arm64.State) (base : Word) (pc : s.pc = base + 168#64) :
    (runDecoded digestReset s).pc = base + 172#64 := by
  change s.pc + 4#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem digestStart_pc {base : Word} (s : Arm64.State) (pc : s.pc = base + 152#64)
    (admitted : Subcall (shortEntry s) 1#64) : (digestStart s).pc = base + 172#64 :=
  digestReset_pc _ _ (admitted.result.returns.trans (shortEntry_effect s pc).link)

set_option maxRecDepth 8192 in
theorem shortDigest_replays {base : Word} (s : Arm64.State)
    (pc : s.pc = base + 152#64) (live : s.status = .Running)
    (admitted : Subcall (shortEntry s) 1#64)
    (loaded : (final base).CodeLoaded (shortReturned s).mem)
    (grant : DigestOutputGrant (digestStart s)) :
    FinalReplay bytes base (shortReturned s) (emitDigest (digestStart s) 8) := by
  have entry := shortEntry_effect s pc
  have valid := admitted.result
  have returnPC : (shortReturned s).pc = base + 168#64 := valid.returns.trans entry.link
  have returnLive : (shortReturned s).status = .Running := valid.running.trans (entry.status.trans live)
  have resetLive : (digestStart s).status = .Running := (digestReset_live _).trans returnLive
  have beginPath : FinalReplay bytes base (shortReturned s) (digestStart s) :=
    FinalReplay.fragment digestReset_checked returnPC loaded resetLive
  have digestPC : (digestStart s).pc = base + 172#64 := digestReset_pc _ _ returnPC
  exact beginPath.trans
    (FinalReplay.emitDigest_replays replayChecks base _ digestPC (beginPath.keepCode loaded) resetLive grant 8 (by decide))

end Crypto.SHA512Blocks.ARM64.Caller
