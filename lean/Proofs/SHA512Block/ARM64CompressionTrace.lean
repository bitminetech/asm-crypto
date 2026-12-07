import Proofs.SHA512Block.ARM64InputTrace
import Proofs.SHA512Block.ARM64ScheduleTrace
import Proofs.SHA512Block.ARM64RoundsTrace
import Proofs.SHA512Block.ARM64FeedTrace
import Proofs.SHA512Block.ARM64CompressionReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Reference.SHA512Block (Word)

def compressorTraceCode : List Arm64.Instr :=
  loadInputCode 16 ++ scheduleCount ++ scheduleLoopCode 64 ++ roundSetup ++ allRoundGroupsCode 10 ++ feedCode 4

private theorem scheduleCount_status (s : Arm64.State) :
    (runDecoded scheduleCount s).status = s.status := rfl

private theorem scheduleEntrySP (s : Arm64.State) (a : CompressionInput s) :
    (scheduleEntry s).sp = s.sp := (scheduleEntry_view s a).2.2.2.1

private theorem schedulePC (s : Arm64.State) (a : CompressionInput s) {base : Word}
    (pc : s.pc = base + 20#64) : (scheduleEntry s).pc = base + 44#64 := by
  rw [(scheduleEntry_view s a).2.2.2.2.2, pc, BitVec.add_assoc]
  rfl

private theorem scheduleStartLive (s : Arm64.State) (a : CompressionInput s) (alive : s.status = .Running) :
    (scheduleEntry s).status = .Running :=
  (scheduleCount_status (loadInputRun s 16)).trans ((loadInputRun_effect s a.input 16 (by decide)).status.trans alive)

private theorem loadFinishedPC (s : Arm64.State) (a : CompressionInput s) {base : Word}
    (pc : s.pc = base + 20#64) : (loadInputRun s 16).pc = base + 40#64 := by
  rw [(loadInputRun_effect s a.input 16 (by decide)).pc, pc, if_pos rfl, BitVec.add_assoc]
  rfl

private theorem expandedPC (s : Arm64.State) (a : CompressionInput s) {base : Word}
    (pc : s.pc = base + 20#64) : (expandedSchedule s).pc = base + 108#64 := by
  rw [(expandedSchedule_view s a).pc, schedulePC s a pc, if_neg (by decide : 64 ≠ 0), BitVec.add_assoc]
  rfl

private theorem roundsPC (s : Arm64.State) (a : CompressionInput s) {base : Word}
    (pc : s.pc = base + 20#64) : (roundsEntry s).pc = base + 136#64 := by
  rw [(setupReady s a).pc, expandedPC s a pc, BitVec.add_assoc]
  rfl

private theorem expandedHash (s : Arm64.State) (a : CompressionInput s) : hashAddress (expandedSchedule s) = hashAddress s :=
  (expandedSchedule_view s a).frame.hash.trans (scheduleEntry_view s a).2.2.2.2.1

private theorem roundsTable (s : Arm64.State) (a : CompressionInput s) :
    (roundsEntry s).readReg64 .x3 = s.pc + 916#64 := by
  rw [(setupReady s a).table, (expandedSchedule_view s a).pc, (scheduleEntry_view s a).2.2.2.2.2,
    if_neg (by decide : 64 ≠ 0), BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

private theorem roundsMsg (s : Arm64.State) (a : CompressionInput s) :
    (roundsEntry s).readReg64 .x4 = s.sp :=
  (setupReady s a).schedule.trans ((expandedSchedule_view s a).frame.stack.trans (scheduleEntrySP s a))

private theorem roundsGrants (s : Arm64.State) (a : CompressionInput s) : RoundsReadAccess (roundsEntry s) := by
  constructor <;> intro j
  · rw [(setupReady s a).memory, roundsTable s a]
    exact expanded_read s a _ (a.tableRead j)
  · rw [(setupReady s a).memory, roundsMsg s a]
    exact expanded_read s a _ (a.scheduleRead j)

private theorem finalHash (s : Arm64.State) (a : CompressionInput s) :
    hashAddress (runGroups (roundsEntry s) 10) = hashAddress s :=
  (runGroups_effect _ (roundsGrants s a) (setupReady s a).counter 10 (by decide)).context.trans
    ((setupReady s a).hashPtr.trans (expandedHash s a))

private theorem feedGrants (s : Arm64.State) (a : CompressionInput s) :
    FeedAccess (runGroups (roundsEntry s) 10) := by
  have effect := runGroups_effect _ (roundsGrants s a) (setupReady s a).counter 10 (by decide)
  constructor <;> intro j
  · rw [finalHash s a, effect.memory, (setupReady s a).memory]
    exact expanded_read s a _ (a.hashAccess.read j)
  · rw [finalHash s a, effect.memory, (setupReady s a).memory]
    exact expanded_write s a _ (a.hashAccess.write j)

private theorem count_tracePublic {img s t u v} {x y : List InstructionObservation}
    (a : Replay img s scheduleCount x u) (b : Replay img t scheduleCount y v) (agree : PublicRegisters [] s t) :
    x = y :=
  (replay_public a b agree (by intro impossible; contradiction) (by decide +kernel)).1

private theorem setup_tracePublic {img s t u v} {x y : List InstructionObservation}
    (a : Replay img s roundSetup x u) (b : Replay img t roundSetup y v) (agree : PublicRegisters [0#5] s t) :
    x = y :=
  (replay_public a b agree (by intro impossible; contradiction) (by decide +kernel)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem compressor_tracePublic {base : Word} {s t : Arm64.State} (a : CompressionInput s) (b : CompressionInput t)
    (pcA : s.pc = base + 20#64) (pcB : t.pc = base + 20#64)
    (textA : (blockProgram base).CodeLoaded s.mem) (textB : (blockProgram base).CodeLoaded t.mem)
    (liveA : s.status = .Running) (liveB : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1) (hash : hashAddress s = hashAddress t) :
    ∃ e, Replay (blockProgram base) s compressorTraceCode e (compressorDigest s) ∧
      Replay (blockProgram base) t compressorTraceCode e (compressorDigest t) := by
  obtain ⟨loads, l, r⟩ := loadInput_tracePublic a.input b.input pcA pcB textA textB liveA liveB sp src
    (a.base.trans (sp.trans b.base.symm)) 16 (by decide)
  have loadCodeA := l.keeps_code (loadInputCode_local 16) textA
  have loadCodeB := r.keeps_code (loadInputCode_local 16) textB
  have countCheck : checkStraightLine blockProgram 40 scheduleCount = true := by decide +kernel
  obtain ⟨countEvents, x⟩ := fragment_replay countCheck (loadFinishedPC s a pcA) loadCodeA
    (scheduleStartLive s a liveA)
  obtain ⟨_, y⟩ := fragment_replay countCheck (loadFinishedPC t b pcB) loadCodeB
    (scheduleStartLive t b liveB)
  have sameCount : PublicRegisters [] (loadInputRun s 16) (loadInputRun t 16) :=
    ⟨(loadFinishedPC s a pcA).trans (loadFinishedPC t b pcB).symm,
      (loadInputRun_effect s a.input 16 (by decide)).stack.trans
        (sp.trans (loadInputRun_effect t b.input 16 (by decide)).stack.symm), by simp⟩
  have counts := count_tracePublic x y sameCount
  have textS := x.keeps_code (checkStraightLine_permitted countCheck) loadCodeA
  have textT := y.keeps_code (checkStraightLine_permitted countCheck) loadCodeB
  have expandedSP := (scheduleEntrySP s a).trans (sp.trans (scheduleEntrySP t b).symm)
  have cursor : scheduleCursor (scheduleEntry s) = scheduleCursor (scheduleEntry t) :=
    (scheduleEntry_view s a).2.1.trans ((congrArg (· + 128#64) sp).trans (scheduleEntry_view t b).2.1.symm)
  obtain ⟨expandEvents, m, n⟩ := scheduleLoop_tracePublic 64 (by decide) (schedule_ready s a) (schedule_ready t b)
    (scheduleEntry_view s a).1 (scheduleEntry_view t b).1 (schedulePC s a pcA) (schedulePC t b pcB) textS textT
    (scheduleStartLive s a liveA) (scheduleStartLive t b liveB) expandedSP cursor
  have scheduleCodeS := m.keeps_code (scheduleLoopCode_local 64) textS
  have scheduleCodeT := n.keeps_code (scheduleLoopCode_local 64) textT
  have readyA := setupReady s a
  have readyB := setupReady t b
  have expandedA := expandedSchedule_view s a
  have expandedB := expandedSchedule_view t b
  have awakeA := readyA.status.trans (expandedA.status.trans (scheduleStartLive s a liveA))
  have awakeB := readyB.status.trans (expandedB.status.trans (scheduleStartLive t b liveB))
  have roundCheck : checkStraightLine blockProgram 108 roundSetup = true := by decide +kernel
  obtain ⟨setupEvents, q⟩ := fragment_replay roundCheck (expandedPC s a pcA) scheduleCodeS awakeA
  obtain ⟨_, w⟩ := fragment_replay roundCheck (expandedPC t b pcB) scheduleCodeT awakeB
  have sideStack := expandedA.frame.stack.trans (expandedSP.trans expandedB.frame.stack.symm)
  have sameSetup : PublicRegisters [0#5] (expandedSchedule s) (expandedSchedule t) := by
    refine ⟨(expandedPC s a pcA).trans (expandedPC t b pcB).symm, sideStack, ?_⟩
    intro j member
    simp only [List.mem_singleton] at member
    subst j
    exact (expandedHash s a).trans (hash.trans (expandedHash t b).symm)
  have sameSetupTrace := setup_tracePublic q w sameSetup
  have slotsS := roundsGrants s a
  have slotsT := roundsGrants t b
  have coord := readyA.stack.trans (sideStack.trans readyB.stack.symm)
  have constant := (roundsTable s a).trans ((congrArg (· + 916#64) (pcA.trans pcB.symm)).trans (roundsTable t b).symm)
  have schedule := (roundsMsg s a).trans (sp.trans (roundsMsg t b).symm)
  have dS := q.keeps_code (checkStraightLine_permitted roundCheck) scheduleCodeS
  have dT := w.keeps_code (checkStraightLine_permitted roundCheck) scheduleCodeT
  obtain ⟨roundEvents, rA, rB⟩ := runGroups_tracePublic slotsS slotsT readyA.counter readyB.counter
    (roundsPC s a pcA) (roundsPC t b pcB) dS dT awakeA awakeB coord constant schedule 10 (by decide)
  have endA := runGroups_effect _ slotsS readyA.counter 10 (by decide)
  have endB := runGroups_effect _ slotsT readyB.counter 10 (by decide)
  have feedA : (runGroups (roundsEntry s) 10).pc = base + 848#64 := by
    rw [endA.pc, roundsPC s a pcA, if_neg (by decide : ¬ 10 < 10), BitVec.add_assoc]
    rfl
  have feedB : (runGroups (roundsEntry t) 10).pc = base + 848#64 := by
    rw [endB.pc, roundsPC t b pcB, if_neg (by decide : ¬ 10 < 10), BitVec.add_assoc]
    rfl
  obtain ⟨finalEvents, eA, eB⟩ := feedRun_tracePublic (feedGrants s a) (feedGrants t b) feedA feedB
    (rA.keeps_code (allRoundGroupsCode_good 10) dS) (rB.keeps_code (allRoundGroupsCode_good 10) dT)
    (endA.status.trans awakeA) (endB.status.trans awakeB) (endA.stack.trans (coord.trans endB.stack.symm))
    ((finalHash s a).trans (hash.trans (finalHash t b).symm)) 4 (by decide)
  exact ⟨loads ++ countEvents ++ expandEvents ++ setupEvents ++ roundEvents ++ finalEvents,
    (((((l.append x).append m).append q).append rA).append eA),
    (((((r.append (counts.symm ▸ y)).append n).append (sameSetupTrace.symm ▸ w)).append rB).append eB)⟩

end Crypto.SHA512Block.ARM64
