import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64SegmentAccess
import Proofs.SHA512Block.RISCV64BlockStartImages
import Proofs.SHA512Block.RISCV64BlockSchedule
import Proofs.SHA512Block.RISCV64ScheduleSail
import Proofs.SHA512Block.RISCV64RoundLoopSail
import Proofs.SHA512Block.SailSHA512ScheduleStartDecode
import Proofs.SHA512Block.SailSHA512RoundEntryDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (Block compress)

theorem segment_sail {image : List (Array UInt8)} {code : List Op} {s : CPU}
    (access : SegmentAccess image code s (execute code s))
    (checked : checkFragment image 0 code = true)
    (valid : (image.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < image.length →
      ChunkImageDecodeAt polyInstruction decodeChunk image m n)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, FrozenRun 0 m s events actual (execute code s) ∧
      StateAgrees actual (execute code s) ∧ SystemRegistersAgree m actual := by
  obtain ⟨events, run⟩ := fragment_replay checked (by simp) access.imageBytes access.executable access.grants
  let scheduled := Crypto.SHA512Block.RISCV64.Replay.unchangedMemory run 0
  have facts := scheduled.placement access.imageBytes access.placement (fun _ _ => trivial)
    (fun _ _ h => h) (access.dataRAM events run)
  obtain ⟨actual, trace, agrees, keeps⟩ := scheduled.to_sail facts valid decode board view
  exact ⟨events, actual, trace, agrees, keeps⟩

private theorem scheduleStart_checked :
    checkFragment scheduleStartImage 0 [scheduleStartCode] = true ∧
      (scheduleStartImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem roundEntry_checked :
    checkFragment roundEntryImage 0 roundEntryCode = true ∧
      (roundEntryImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem scheduleStart_sail (s : CPU)
    (access : SegmentAccess scheduleStartImage [scheduleStartCode] s (scheduleStartCode.step s))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (scheduleStartCode.step s) ∧
      StateAgrees out (scheduleStartCode.step s) ∧ SystemRegistersAgree m out := by
  apply segment_sail access scheduleStart_checked.1 scheduleStart_checked.2 _ board view
  intro machine i profile inside
  apply sha512schedulestartDecodeAtStarts machine profile i
  have starts : (List.range scheduleStartImage.length) = checkedSHA512ScheduleStartStarts :=
    Option.some.inj sha512schedulestartDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

private theorem roundEntry_sail (s : CPU)
    (access : SegmentAccess roundEntryImage roundEntryCode s (execute roundEntryCode s))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (execute roundEntryCode s) ∧
      StateAgrees out (execute roundEntryCode s) ∧ SystemRegistersAgree m out := by
  apply segment_sail access roundEntry_checked.1 roundEntry_checked.2 _ board view
  intro machine i profile inside
  apply sha512roundentryDecodeAtStarts machine profile i
  have starts : (List.range roundEntryImage.length) = checkedSHA512RoundEntryStarts :=
    Option.some.inj sha512roundentryDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

structure BlockCorePlacement (s : CPU) where
  parse : SegmentAccess inputLoopImage (inputBlockOps 16) s (blockParsed s)
  scheduleSetup : SegmentAccess scheduleStartImage [scheduleStartCode] (blockParsed s) (blockScheduleStart s)
  schedule : SegmentAccess scheduleIterationImage (scheduleIterations 64) (blockScheduleStart s) (blockScheduled s)
  roundSetup : SegmentAccess roundEntryImage roundEntryCode (blockScheduled s) (blockRoundsStart s)
  rounds : SegmentAccess roundLoopImage (iterateGroups 10) (blockRoundsStart s) (blockRoundsDone s)
  digest : SegmentAccess feedForwardImage (feedWords 8) (blockRoundsDone s) (blockCore s)

attribute [local irreducible] loadWords runSchedule runGroups feedWords roundEntryCode

/-- Execute the compressor body on one block, from the first input-word
header through the eight feed-forward stores. -/
theorem blockCore_sail (s : CPU) (block : Block) (ready : CoreInput s block)
    (place : BlockCorePlacement s) {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events out, FrozenRun 0 m s events out (blockCore s) ∧
      StateAgrees out (blockCore s) ∧ SystemRegistersAgree m out ∧
      ∀ i : Fin 8,
        (blockCore s).mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) =
          (compress block (inputHash s)).words.get i := by
  obtain ⟨readEvents, readMachine, readRun, readView, readSys, _⟩ :=
    inputBlock_sail s block ready.layout ready.counter ready.words place.parse.imageBytes
      place.parse.executable place.parse.grants place.parse.placement place.parse.dataRAM board view
  obtain ⟨setEvents, setMachine, setRun, setView, setSys⟩ :=
    scheduleStart_sail (blockParsed s) place.scheduleSetup (board.of_system readSys) readView
  have sysSet := readSys.trans setSys
  obtain ⟨count, pointer, words⟩ := blockScheduleStart_ready s block ready
  obtain ⟨schedEvents, schedMachine, schedRun, schedView, schedSys, _⟩ :=
    schedule_sail (blockScheduleStart s) block (s.reg 2#5) count pointer words
      place.schedule.imageBytes place.schedule.executable place.schedule.grants place.schedule.placement
      place.schedule.dataRAM (board.of_system sysSet) setView
  have sysSched := sysSet.trans schedSys
  obtain ⟨loadEvents, loadMachine, loadRun, loadView, loadSys⟩ :=
    roundEntry_sail (blockScheduled s) place.roundSetup (board.of_system sysSched) schedView
  have sysLoad := sysSched.trans loadSys
  have rounds : (blockRoundsStart s).reg 26#5 = 10#64 :=
    (roundEntry_effect (blockScheduled s)).2.2.2.2.2.1
  obtain ⟨roundEvents, roundMachine, roundRun, roundView, roundSys, _⟩ :=
    eighty_rounds_sail (blockRoundsStart s) rounds place.rounds.imageBytes place.rounds.executable
      place.rounds.grants place.rounds.placement place.rounds.dataRAM (board.of_system sysLoad) loadView
  have sysRound := sysLoad.trans roundSys
  obtain ⟨outEvents, outMachine, outRun, outView, outSys, _⟩ :=
    feedForward_sail (blockRoundsDone s) place.digest.imageBytes place.digest.executable place.digest.grants
      place.digest.placement place.digest.dataRAM (board.of_system sysRound) roundView
  exact ⟨readEvents ++ (setEvents ++ (schedEvents ++ (loadEvents ++ (roundEvents ++ outEvents)))), outMachine,
    frozen_append readRun (frozen_append setRun (frozen_append schedRun
      (frozen_append loadRun (frozen_append roundRun outRun)))),
    outView, sysRound.trans outSys, blockCore_reference s block ready⟩

private theorem scheduleStart_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (access : SegmentAccess scheduleStartImage [scheduleStartCode] s (scheduleStartCode.step s)) :
    ScopedSeedPhase scope s (scheduleStartCode.step s) := by
  apply ScopedSeedPhase.segment access scheduleStart_checked.1 scheduleStart_checked.2
  intro machine i profile inside
  apply sha512schedulestartDecodeAtStarts machine profile i
  rw [← Option.some.inj sha512schedulestartDecodeStartsComplete]
  exact List.mem_range.mpr inside

private theorem roundEntry_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU)
    (access : SegmentAccess roundEntryImage roundEntryCode s (execute roundEntryCode s)) :
    ScopedSeedPhase scope s (execute roundEntryCode s) := by
  apply ScopedSeedPhase.segment access roundEntry_checked.1 roundEntry_checked.2
  intro machine i profile inside
  apply sha512roundentryDecodeAtStarts machine profile i
  rw [← Option.some.inj sha512roundentryDecodeStartsComplete]
  exact List.mem_range.mpr inside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blockCore_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (block : Block)
    (ready : CoreInput s block) (place : BlockCorePlacement s) : ScopedSeedPhase scope s (blockCore s) := by
  have read : ScopedSeedPhase scope s (blockParsed s) := inputBlock_borrowed s ready.layout ready.counter place.parse
  have setup := scheduleStart_borrowed (scope := scope) (blockParsed s) place.scheduleSetup
  obtain ⟨count, _, _⟩ := blockScheduleStart_ready s block ready
  have extend : ScopedSeedPhase scope (blockScheduleStart s) (blockScheduled s) :=
    schedule_borrowed (blockScheduleStart s) count place.schedule
  have work := roundEntry_borrowed (scope := scope) (blockScheduled s) place.roundSetup
  have rounds : (blockRoundsStart s).reg 26#5 = 10#64 :=
    (roundEntry_effect (blockScheduled s)).2.2.2.2.2.1
  have compress : ScopedSeedPhase scope (blockRoundsStart s) (blockRoundsDone s) :=
    eighty_rounds_borrowed (blockRoundsStart s) rounds place.rounds
  have digest : ScopedSeedPhase scope (blockRoundsDone s) (blockCore s) :=
    feedForward_borrowed (blockRoundsDone s) place.digest
  exact read.trans (setup.trans (extend.trans (work.trans (compress.trans digest))))

end Crypto.SHA512Block.RISCV64
