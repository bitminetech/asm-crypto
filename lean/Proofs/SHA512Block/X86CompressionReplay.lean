import Proofs.SHA512Block.X86CompressionPhases

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

structure CompressionPlacement (base : Val) (authority : Authority) (s : Cpu) where
  unpack : ∀ i < 16, FragmentPlacement base authority (unpackRun s i) unpackWord ∧
    FragmentPlacement base authority (run unpackWord (unpackRun s i)) unpackWordLatch
  schedule : SchedulePlacement base authority 64 (unpackRun s 16)
  setup : FragmentPlacement base authority (expandedSchedule s) roundSetup
  rounds : ∀ i < 10, groupPlacement base authority (runGroups (roundsEntry s) i)
  feed : ∀ i < 8, ParcelPlacement base authority (feedForward (runGroups (roundsEntry s) 10) i) (digestAdd i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 350000 in
theorem compressor_replays (base : Val) (authority : Authority) (s : Cpu)
    (place : CompressionPlacement base authority s) : BlockPhase base authority s (compressorDigest s) := by
  have unpack := unpack_replays base authority s 16 place.unpack
  have schedule : BlockPhase base authority (unpackRun s 16) (expandedSchedule s) := by
    unfold expandedSchedule
    exact schedule_replays base authority 64 (unpackRun s 16) place.schedule
  have rounds := groups_replay base authority (roundsEntry s) 10 place.rounds
  have feed := feed_replay base authority (runGroups (roundsEntry s) 10) 8 place.feed
  unfold compressorDigest
  have setup : BlockPhase base authority (expandedSchedule s) (roundsEntry s) := by
    unfold roundsEntry
    exact BlockPhase.fragment place.setup
  exact unpack.trans (schedule.trans (setup.trans (rounds.trans feed)))

end Crypto.SHA512Block.X86_64
