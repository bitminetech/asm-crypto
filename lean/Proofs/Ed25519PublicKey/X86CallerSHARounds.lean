import Proofs.Ed25519PublicKey.X86SHAFeedAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)

structure CallerSHARounds (windows : Bool) (base : Val) (auth : Authority) (s final : Cpu) where
  schedule : CallerSHASchedule windows base auth s final
  core : CompressionPlacement (imageBase windows base .shaBlocks) auth (blockPrepared (finalBlockEntry final))
  text : loaded blockImage (imageBase windows base .shaBlocks) (blockCompressed (finalBlockEntry final))

private structure CoreRoundAccess (base : Val) (auth : Authority) (s : Cpu) where
  setup : FragmentPlacement base auth (expandedSchedule s) roundSetup
  rounds : ∀ i < 10, groupPlacement base auth (runGroups (roundsEntry s) i)
  feed : ∀ i < 8, ParcelPlacement base auth (feedForward (runGroups (roundsEntry s) 10) i) (digestAdd i)
  text : loaded blockImage base (compressorDigest s)

set_option maxRecDepth 8192 in
private theorem shaFeedMemoryAfterRounds {base auth launch} (rounds : SHARoundsMemory base auth launch)
    (endText : loaded blockImage base (runGroups launch 10))
    (read : ∀ j < 64, canonical (launch.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      auth.readable (launch.regs.get .rdi + BitVec.ofNat 64 j))
    (write : ∀ j < 64, canonical (launch.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      auth.writable (launch.regs.get .rdi + BitVec.ofNat 64 j)) :
    SHAFeedMemory base auth (runGroups launch 10) := by
  have can : canonical launch.rip = true := by rw [rounds.pc]; exact (rounds.code.code 179 (by decide +kernel)).1
  have loop := runGroups_effect launch rounds.live rounds.index can 10 (by decide)
  have pc : (runGroups launch 10).rip = base + 1063#64 := by
    rw [loop.pc, rounds.pc, if_neg (by decide : ¬ (10 : Nat) < 10), BitVec.add_assoc]
    rfl
  have hash := runGroups_keeps_reg launch rounds.live rounds.index can 10 (by decide) .rdi (by decide) (by decide +kernel)
  exact ⟨pc, endText, rounds.code, loop.live, by intro j fit; rw [hash]; exact read j fit,
    by intro j fit; rw [hash]; exact write j fit⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
private noncomputable opaque shaCoreRounds {base auth s} (entry : SHARoundSetupMemory base auth (expandedSchedule s))
    (tableRead : ∀ j < 640, canonical (base + 1136#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (base + 1136#64 + BitVec.ofNat 64 j))
    (scheduleRead : ∀ j < 640, canonical ((expandedSchedule s).regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.readable ((expandedSchedule s).regs.get .rsp + BitVec.ofNat 64 j))
    (hashWrite : ∀ j < 64, canonical ((expandedSchedule s).regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      auth.writable ((expandedSchedule s).regs.get .rdi + BitVec.ofNat 64 j)) : CoreRoundAccess base auth s := by
  let start := expandedSchedule s
  let launch := roundsEntry s
  obtain ⟨setup, text⟩ := seedSHARoundSetup_fromMemory entry
  have view := roundSetup_effect start entry.live
  have launchPC : launch.rip = base + 179#64 := by
    rw [show launch.rip = _ from view.pc, show start.rip = _ from entry.pc, BitVec.add_assoc]
    rfl
  have table : launch.regs.get .rcx = base + 1136#64 := by
    rw [show launch.regs.get .rcx = _ from view.table, show start.rip = _ from entry.pc, BitVec.add_assoc]
    rfl
  have rounds : SHARoundsMemory base auth launch :=
    ⟨launchPC, text, entry.code, view.awake, view.counter,
      by intro j fit; rw [show launch.regs.get .rsp = _ from view.stack]; exact scheduleRead j fit,
      by intro j fit; rw [table]; exact tableRead j fit⟩
  obtain ⟨paths, endText⟩ := seedSHARounds_fromMemory rounds
  have feed := shaFeedMemoryAfterRounds rounds endText
    (by intro j fit; rw [show launch.regs.get .rdi = _ from view.hashPtr]; exact entry.read j fit)
    (by intro j fit; rw [show launch.regs.get .rdi = _ from view.hashPtr]; exact hashWrite j fit)
  have tail := seedSHAFeed_fromMemory feed
  exact ⟨setup, paths, tail.placement, tail.text⟩

private theorem expandedHashAddress {windows base auth s final} (scheduled : CallerSHASchedule windows base auth s final) :
    (expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rdi =
      s.regs.get .rsp - 1416#64 + 768#64 := by
  rw [scheduled.hash]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private noncomputable opaque assembleCompression {base auth s} (unpack : SHAUnpackMemory base auth s)
    (schedule : SchedulePlacement base auth 64 (unpackRun s 16)) (rounds : CoreRoundAccess base auth s) :
    CompressionPlacement base auth s :=
  ⟨seedSHAUnpack_fromMemory unpack, schedule, rounds.setup, rounds.rounds, rounds.feed⟩

private theorem compressed_shape (s : Cpu) : compressorDigest (blockPrepared s) = blockCompressed s := rfl

private theorem shaCoreRoundStart {windows base auth s final}
    (scheduled : CallerSHASchedule windows base auth s final)
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    SHARoundSetupMemory (imageBase windows base .shaBlocks) auth (expandedSchedule (blockPrepared (finalBlockEntry final))) := by
  refine ⟨scheduled.pc, scheduled.text, scheduled.unpack.input.code, scheduled.live, ?_⟩
  intro j fit
  rw [expandedHashAddress scheduled, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stackRead _ (by omega)

private theorem shaCoreRoundScheduleRead {windows base auth s final}
    (scheduled : CallerSHASchedule windows base auth s final)
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    ∀ j < 640, canonical ((expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.readable ((expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rsp + BitVec.ofNat 64 j) := by
  intro j fit
  rw [scheduled.stack]
  exact stackRead j (by omega)

private theorem shaCoreRoundHashWrite {windows base auth s final}
    (scheduled : CallerSHASchedule windows base auth s final)
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    ∀ j < 64, canonical ((expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      auth.writable ((expandedSchedule (blockPrepared (finalBlockEntry final))).regs.get .rdi + BitVec.ofNat 64 j) := by
  intro j fit
  rw [expandedHashAddress scheduled, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stackWrite _ (by omega)

set_option maxRecDepth 8192 in
noncomputable def publicKeySHA_roundMemory {windows base auth s final}
    (scheduled : CallerSHASchedule windows base auth s final)
    (tableRead : ∀ j < 640, canonical (imageBase windows base .shaBlocks + 1136#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (imageBase windows base .shaBlocks + 1136#64 + BitVec.ofNat 64 j))
    (stackRead : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (stackWrite : ∀ j < 1416, canonical ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerSHARounds windows base auth s final := by
  let start := imageBase windows base .shaBlocks
  let block := blockPrepared (finalBlockEntry final)
  let placed : CoreRoundAccess start auth block :=
    shaCoreRounds (shaCoreRoundStart scheduled stackRead) tableRead
      (shaCoreRoundScheduleRead scheduled stackRead) (shaCoreRoundHashWrite scheduled stackWrite)
  let core : CompressionPlacement start auth block :=
    assembleCompression scheduled.unpack.input scheduled.access placed
  refine ⟨scheduled, core, ?_⟩
  exact Eq.mp (congrArg (loaded blockImage start) (compressed_shape (finalBlockEntry final))) placed.text

end Crypto.Ed25519.PublicKey.X86_64
