import Proofs.Ed25519PointEncode.ARM64PowerTail

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch_effect linkedBranch_replays)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted localInstruction)

theorem branchLinked {program : Program} {s out : State} {delta : Word}
    {seen : List InstructionObservation} (run : Replay program s [.bl delta] seen out) :
    LinkedExecution (fun _ : Unit => program) s seen out := by
  cases run with
  | step live site fetch tail =>
    cases tail with
    | nil _ after => exact .step (routine := ()) (.call delta) live site fetch (.nil _ after)

theorem fieldPrefixReplay {base : Word} {c : Invocation base} {s : State} {stage : FieldStage}
    (tail : FieldTail c s stage) :
    let prepared := runDecoded stage.args s
    ∃ seen, Replay (image base) s stage.args seen prepared ∧
      Replay (image base) prepared [.bl stage.displacement]
        [instructionObservation (.bl stage.displacement) prepared] (stage.enter s) ∧
      prepared.pc = base + BitVec.ofNat 64 stage.site := by
  let prepared := runDecoded stage.args s
  have branch := linkedBranch_effect prepared stage.displacement
  obtain ⟨_, _, _, _, _, live, _, pc, _⟩ := stage.arguments s
  have running : prepared.status = .Running := branch.status.symm.trans (live.trans tail.live)
  have preparedPC : prepared.pc = base + BitVec.ofNat 64 stage.site := by
    have after : prepared.pc + stage.displacement = s.pc + BitVec.ofNat 64 (stage.target - stage.start) :=
      branch.target.symm.trans pc
    rw [tail.pc] at after
    cases stage
    · change prepared.pc + 1212#64 = base + 56#64 + 1224#64 at after
      change prepared.pc = base + 68#64
      bv_omega
    · change prepared.pc + 1196#64 = base + 72#64 + 1208#64 at after
      change prepared.pc = base + 84#64
      bv_omega
    · change prepared.pc + 1056#64 = base + 88#64 + 1064#64 at after
      change prepared.pc = base + 96#64
      bv_omega
    · change prepared.pc + 1044#64 = base + 100#64 + 1052#64 at after
      change prepared.pc = base + 108#64
      bv_omega
  obtain ⟨argsSeen, argsRun⟩ := fragment_replay stage.decoded.1 tail.pc tail.encoder running
  have all : stage.args.all localInstruction = true := checkStraightLine_permitted stage.decoded.1
  have code := argsRun.keeps_code all tail.encoder
  have siteFits : stage.site < 2^64 := by cases stage <;> decide
  have branchRun := linkedBranch_replays instructions base prepared stage.site stage.displacement
    siteFits stage.decoded.2 preparedPC code running
  exact ⟨argsSeen, argsRun, branchRun, preparedPC⟩

theorem fieldPrefix {base : Word} {c : Invocation base} {s : State} {stage : FieldStage}
    (tail : FieldTail c s stage) :
    ∃ seen, LinkedExecution (fun _ : Unit => image base) s seen (stage.enter s) ∧
      seen.length = stage.args.length + 1 := by
  obtain ⟨_, argsRun, branchRun, _⟩ := fieldPrefixReplay tail
  have args := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => image base) (routine := ()) argsRun
    (checkStraightLine_permitted stage.decoded.1)
  exact ⟨_, args.append (branchLinked branchRun), by rw [List.length_append, argsRun.event_count]; rfl⟩

end Crypto.Ed25519.PointEncode.ARM64
