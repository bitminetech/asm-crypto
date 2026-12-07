import Proofs.SHA512Block.ARM64BlockReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem scheduleCount_checked : checkStraightLine blockProgram 40 scheduleCount = true := by decide +kernel
private theorem countStatus (s : Arm64.State) : (runDecoded scheduleCount s).status = s.status := rfl

private theorem roundSetup_checked : checkStraightLine blockProgram 108 roundSetup = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem compressor_replays (base : Word) (s : Arm64.State) (inv : CompressionInput s)
    (pc : s.pc = base + 20#64) (loaded : (blockProgram base).CodeLoaded s.mem) (running : s.status = .Running) :
    BlockPath base s (compressorDigest s) := by
  have unpacked := loadInputRun_effect s inv.input 16 (by decide)
  have before := scheduleEntry_view s inv
  have expanded := expandedSchedule_view s inv
  have setup := setupReady s inv
  have loads := loadInputRun_replays base s inv.input pc loaded running 16 (by decide)
  have counterPC : (loadInputRun s 16).pc = base + BitVec.ofNat 64 40 := by
    rw [unpacked.pc, pc, if_pos rfl, BitVec.add_assoc]
    rfl
  have countLive : (scheduleEntry s).status = .Running :=
    (countStatus (loadInputRun s 16)).trans (unpacked.status.trans running)
  have counted : BlockPath base (loadInputRun s 16) (scheduleEntry s) :=
    BlockPath.fragment scheduleCount_checked counterPC (loads.keepCode loaded) countLive
  have prep := loads.trans counted
  have schedulePC : (scheduleEntry s).pc = base + 44#64 := by
    rw [before.2.2.2.2.2, pc, BitVec.add_assoc]
    rfl
  have extended : BlockPath base (scheduleEntry s) (expandedSchedule s) :=
    extendScheduleRun_replays 64 base _ (by decide) before.1 (schedule_ready s inv)
      schedulePC (prep.keepCode loaded) countLive
  have schedule := prep.trans extended
  have setupPC : (expandedSchedule s).pc = base + BitVec.ofNat 64 108 := by
    rw [expanded.pc, schedulePC, if_neg (by decide : 64 ≠ 0), BitVec.add_assoc]
    rfl
  have roundLive : (roundsEntry s).status = .Running := setup.status.trans (expanded.status.trans countLive)
  have loadedRounds : BlockPath base (expandedSchedule s) (roundsEntry s) :=
    BlockPath.fragment roundSetup_checked setupPC (schedule.keepCode loaded) roundLive
  have entry := schedule.trans loadedRounds
  have roundPC : (roundsEntry s).pc = base + 136#64 := by
    rw [setup.pc, setupPC, BitVec.add_assoc]
    rfl
  have table : (roundsEntry s).readReg64 .x3 = s.pc + 916#64 := by
    rw [setup.table, expanded.pc, before.2.2.2.2.2, if_neg (by decide : 64 ≠ 0),
      BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
    rfl
  have stack : (roundsEntry s).readReg64 .x4 = s.sp :=
    setup.schedule.trans (expanded.frame.stack.trans before.2.2.2.1)
  have grants : RoundsReadAccess (roundsEntry s) := by
    constructor <;> intro j
    · rw [setup.memory, table]
      exact expanded_read s inv _ (inv.tableRead j)
    · rw [setup.memory, stack]
      exact expanded_read s inv _ (inv.scheduleRead j)
  have allRounds := runGroups_replays base (roundsEntry s) grants setup.counter roundPC
    (entry.keepCode loaded) roundLive 10 (by decide)
  have through := entry.trans allRounds
  have group := runGroups_effect (roundsEntry s) grants setup.counter 10 (by decide)
  have feedPC : (runGroups (roundsEntry s) 10).pc = base + 848#64 := by
    rw [group.pc, roundPC, if_neg (by decide : ¬ 10 < 10), BitVec.add_assoc]
    rfl
  have baseHash : hashAddress (runGroups (roundsEntry s) 10) = hashAddress s :=
    group.context.trans (setup.hashPtr.trans (expanded.frame.hash.trans before.2.2.2.2.1))
  have accesses : FeedAccess (runGroups (roundsEntry s) 10) := by
    constructor <;> intro i
    · rw [baseHash, group.memory, setup.memory]
      exact expanded_read s inv _ (inv.hashAccess.read i)
    · rw [baseHash, group.memory, setup.memory]
      exact expanded_write s inv _ (inv.hashAccess.write i)
  exact through.trans (feedRun_replays base _ accesses feedPC (through.keepCode loaded)
    (group.status.trans roundLive) 4 (by decide))

end Crypto.SHA512Block.ARM64
