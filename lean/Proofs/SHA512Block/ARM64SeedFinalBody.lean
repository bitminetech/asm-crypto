import Proofs.SHA512Block.ARM64SeedFinalPrepare
import Proofs.SHA512Block.ARM64OneBlockReplay
import Proofs.X25519Invert.ARM64Call

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta)
open Crypto.Poly1305.ARM64 (Replay localInstruction local_codeLoaded checkStraightLine decodeAt)
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (loaded_fetch_of_fetch)

def compressionArgs := seedCallCode.take 3
def compressionBL : Arm64.Instr := .bl 76#64
def finalCallSite (s : Arm64.State) := runDecoded compressionArgs (finalPadLength s)
def finalBlockEntry (s : Arm64.State) := runDecoded [compressionBL] (finalCallSite s)
def finalBlockReturned (s : Arm64.State) := oneBlockReturn (finalBlockEntry s)
def digestInitialize : List Arm64.Instr := [.moveWide .W64 .MOVZ .x10 0#16 0]
def finalEmitStart (s : Arm64.State) := runDecoded digestInitialize (finalBlockReturned s)
def finalEmitted (s : Arm64.State) := emitDigest (finalEmitStart s) 8

private theorem finalArgs_checked : checkStraightLine seedFinalProgram 152 compressionArgs = true := by decide +kernel
private theorem finalCall_checked : decodeAt seedFinalProgram 164 = some compressionBL := by decide +kernel
private theorem digestInitialize_status (s : Arm64.State) : (runDecoded digestInitialize s).status = s.status := rfl

private theorem digestInitialize_pc (s : Arm64.State) : (runDecoded digestInitialize s).pc = s.pc + 4#64 := rfl

private theorem initDigest_checked : checkStraightLine seedFinalProgram 168 digestInitialize = true := by decide +kernel

private theorem finalArgs_effect (s : Arm64.State) :
    let out := runDecoded compressionArgs s
    out.pc = s.pc + 12#64 ∧ out.status = s.status := by
  simp (config := {decide := true}) [compressionArgs, seedCallCode, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execMoveWide,
    Arm64.State.writeReg, Arm64.State.advancePC, BitVec.add_assoc]

private theorem finalLink_state (s : Arm64.State) :
    let out := runDecoded [compressionBL] s
    out.pc = s.pc + 76#64 ∧ out.readReg64 .lr = s.pc + 4#64 ∧ out.mem = s.mem ∧ out.status = s.status := by
  simp (config := {decide := true}) [compressionBL, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
private theorem call_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 164#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running) :
    Replay (seedFinalProgram base) s [compressionBL] [instructionObservation compressionBL s]
      (runDecoded [compressionBL] s) := by
  have offset : (s.pc - base).toNat = 164 := by rw [pc, address_delta]; rfl
  have expected : (seedFinalProgram base).fetch s.pc = some compressionBL := by
    change ((seedFinalProgram base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact finalCall_checked
  exact .step running expected (loaded_fetch_of_fetch loaded expected) (.nil _ ((finalLink_state s).2.2.2.trans running))

private theorem preserveCode {image target : Arm64.Program} {s out : Arm64.State} {ops : List Arm64.Instr}
    {events : List InstructionObservation} (path : Replay image s ops events out)
    (approved : ops.all localInstruction = true) (loaded : target.CodeLoaded s.mem) : target.CodeLoaded out.mem := by
  induction path with
  | nil => exact loaded
  | @step _ _ op _ _ _ _ _ later ih =>
    simp only [List.all_cons, Bool.and_eq_true] at approved
    exact ih approved.2 (local_codeLoaded op approved.1 _ loaded)

private theorem final_before_running (base : Word) (s : Arm64.State) (inv : SeedPadPlacement s)
    (pc : s.pc = base + 40#64) (code : (seedFinalProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    FinalPath base s (finalCallSite s) ∧ (finalCallSite s).pc = base + 164#64 ∧ (finalCallSite s).status = .Running := by
  obtain ⟨prepared, finish⟩ := finalPadLength_replays base s inv pc code live
  have copy := prepared
  obtain ⟨_, _, replay, _⟩ := copy
  have args := finalArgs_effect (finalPadLength s)
  have awake := args.2.trans replay.done_running
  have tail := FinalPath.fragment finalArgs_checked finish (prepared.keepCode code) awake
  refine ⟨prepared.trans tail, ?_, awake⟩
  rw [show (finalCallSite s).pc = _ from args.1, finish, BitVec.add_assoc]
  rfl

theorem finalBlock_enterFromPadded {base s}
    (pc : (finalPadLength s).pc = base + 152#64)
    (text : (seedFinalProgram base).CodeLoaded (finalPadLength s).mem)
    (live : (finalPadLength s).status = .Running) :
    FinalPath base (finalPadLength s) (finalCallSite s) ∧
    Replay (seedFinalProgram base) (finalCallSite s) [compressionBL]
      [instructionObservation compressionBL (finalCallSite s)] (finalBlockEntry s) ∧
    (finalBlockEntry s).pc = base + 240#64 ∧ (finalBlockEntry s).status = .Running := by
  have view := finalArgs_effect (finalPadLength s)
  have siteLive := view.2.trans live
  have sitePC : (finalCallSite s).pc = base + 164#64 := by
    rw [show (finalCallSite s).pc = _ from view.1, pc, BitVec.add_assoc]
    rfl
  have front : FinalPath base (finalPadLength s) (finalCallSite s) :=
    FinalPath.fragment finalArgs_checked pc text siteLive
  have branch := call_replays base (finalCallSite s) sitePC (front.keepCode text) siteLive
  have result := finalLink_state (finalCallSite s)
  have target : (finalBlockEntry s).pc = base + 240#64 := by
    rw [show (finalBlockEntry s).pc = _ from result.1, sitePC, BitVec.add_assoc]
    rfl
  exact ⟨front, branch, target, result.2.2.2.trans siteLive⟩


structure FinalBodyPlacement (base : Word) (s : Arm64.State) : Prop where
  padding : SeedPadPlacement s
  words : OneBlockInput (finalBlockEntry s)
  blockCode : (blockProgram (base + 240#64)).CodeLoaded (finalBlockEntry s).mem
  digest : DigestOutputGrant (finalEmitStart s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem finalBody_replays (base : Word) (s : Arm64.State) (placement : FinalBodyPlacement base s)
    (pc : s.pc = base + 40#64) (code : (seedFinalProgram base).CodeLoaded s.mem) (live : s.status = .Running) :
    FinalPath base s (finalCallSite s) ∧
    Replay (seedFinalProgram base) (finalCallSite s) [compressionBL]
      [instructionObservation compressionBL (finalCallSite s)] (finalBlockEntry s) ∧
    BlockPath (base + 240#64) (finalBlockEntry s) (finalBlockReturned s) ∧
    FinalPath base (finalBlockReturned s) (finalEmitted s) ∧
    (finalEmitted s).pc = base + 196#64 ∧ (seedFinalProgram base).CodeLoaded (finalEmitted s).mem := by
  obtain ⟨front, sitePC, siteLive⟩ := final_before_running base s placement.padding pc code live
  have link := finalLink_state (finalCallSite s)
  have entered : (finalBlockEntry s).pc = base + 240#64 := by
    rw [show (finalBlockEntry s).pc = _ from link.1, sitePC, BitVec.add_assoc]
    rfl
  have called := call_replays base (finalCallSite s) sitePC (front.keepCode code) siteLive
  obtain ⟨body, result⟩ := oneBlock_replays (base + 240#64) _ placement.words entered placement.blockCode
    (link.2.2.2.trans siteLive)
  have ret : (finalBlockReturned s).pc = base + 168#64 := by
    rw [show (finalBlockReturned s).pc = _ from result.returns,
      show (finalBlockEntry s).readReg64 .lr = _ from link.2.1, sitePC, BitVec.add_assoc]
    rfl
  have kept : (seedFinalProgram base).CodeLoaded (finalBlockEntry s).mem := by
    rw [show (finalBlockEntry s).mem = _ from link.2.2.1]
    exact front.keepCode code
  obtain ⟨is, ev, replay, forms⟩ := body
  have back := preserveCode replay forms kept
  have initStatus : (finalEmitStart s).status = .Running :=
    (digestInitialize_status (finalBlockReturned s)).trans replay.done_running
  have readyOutput : FinalPath base (finalBlockReturned s) (finalEmitStart s) :=
    FinalPath.fragment initDigest_checked ret back initStatus
  have loopPC : (finalEmitStart s).pc = base + 172#64 := by
    rw [finalEmitStart, digestInitialize_pc, ret, BitVec.add_assoc]
    rfl
  have loop := emitDigest_replays base (finalEmitStart s) loopPC (readyOutput.keepCode back) initStatus placement.digest 8 (by decide)
  have endPC : (finalEmitted s).pc = base + 196#64 := by
    rw [show (finalEmitted s).pc = _ from (emitDigest_effect _ placement.digest 8 (by decide)).pc,
      loopPC, if_pos rfl, BitVec.add_assoc]
    rfl
  have outputPath := readyOutput.trans loop
  exact ⟨front, called, ⟨is, ev, replay, forms⟩, outputPath, endPC, outputPath.keepCode back⟩

theorem finalPadLength_stack (s : Arm64.State) (a : SeedPadPlacement s) : (finalPadLength s).sp = s.sp := by
  let marked := markerRun s
  let zeroed := seedZeroPrefix marked 95
  have marker := seedMarker_effect s a.marker
  have zeros := seedZeroPrefix_effect marked marker.cursor a.zero 95 (by decide)
  have exit := zeroTest_effect zeroed ⟨128, by decide⟩ zeros.cursor
  have skip := seedSkip_effect (finalPadRun s) (padControl s a).count
  exact (seedLength_effect (finalPadSkipped s) a.length).stack.trans
    (skip.stack.trans (exit.stack.trans (zeros.stack.trans marker.stack)))

private theorem blockCall_asCode (s : Arm64.State) :
    finalBlockEntry s = runDecoded seedCallCode (finalPadLength s) := by
  have code (u : Arm64.State) :
      runDecoded [compressionBL] (runDecoded compressionArgs u) = runDecoded seedCallCode u := rfl
  exact code _

theorem finalBlock_callView (s : Arm64.State) : SeedCallView (finalPadLength s) (finalBlockEntry s) := by
  rw [blockCall_asCode]
  exact seedCall_effect _


end Crypto.SHA512Block.ARM64
