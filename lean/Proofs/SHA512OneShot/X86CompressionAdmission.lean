import Proofs.Ed25519PublicKey.X86SHAFeedAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (SHAUnpackMemory SHAScheduleMemory unpack_keepsText seedSHASchedule_fromMemory
  SHARoundSetupMemory SHARoundsMemory SHAFeedMemory seedSHARoundSetup_fromMemory seedSHARounds_fromMemory
  seedSHAFeed_fromMemory seedSHAUnpack_fromMemory)

private structure SHAScheduleResult (base : Val) (auth : Authority) (source : Cpu) : Prop where
  access : SchedulePlacement base auth 64 (unpackRun source 16)
  text : loaded blockImage base (expandedSchedule source)
  pc : (expandedSchedule source).rip = base + 142#64
  live : (expandedSchedule source).ms = none
  stack : (expandedSchedule source).regs.get .rsp = source.regs.get .rsp
  hash : (expandedSchedule source).regs.get .rdi = source.regs.get .rdi

set_option maxRecDepth 8192 in
private theorem callerSHASchedule_core {base auth source}
    (unpack : SHAUnpackMemory base auth source)
    (read : ∀ j < 640, canonical (source.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.readable (source.regs.get .rsp + BitVec.ofNat 64 j))
    (write : ∀ j < 640, canonical (source.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      auth.writable (source.regs.get .rsp + BitVec.ofNat 64 j)) : SHAScheduleResult base auth source := by
  let prepared := unpackRun source 16
  let expanded := expandedSchedule source
  have loader := unpackRun_effect source unpack.ready 16 (by decide)
  have pc : prepared.rip = base + 59#64 := by
    rw [show prepared.rip = _ from loader.pc, if_pos rfl, unpack.origin, BitVec.add_assoc]
    rfl
  have schedule : SHAScheduleMemory base auth prepared :=
    ⟨pc, unpack_keepsText unpack 16 (by decide), unpack.code, loader.ready,
      by intro j fit; rw [show prepared.regs.get .rsp = _ from loader.stack]; exact read j fit,
      by intro j fit; rw [show prepared.regs.get .rsp = _ from loader.stack]; exact write j fit⟩
  obtain ⟨lane, text⟩ := seedSHASchedule_fromMemory schedule 64 16 (by decide) (by decide) loader.index
  have can : canonical prepared.rip = true := by rw [pc]; exact (schedule.code.code 59 (by decide +kernel)).1
  have effect := extendScheduleRun_effect 64 prepared 16 (by decide) loader.ready can loader.index
  refine ⟨lane, text, ?_, effect.live, effect.stack.trans loader.stack, effect.hash.trans loader.hash⟩
  rw [show expanded.rip = _ from effect.pc, pc, if_pos (by decide : 64 ≠ 0 ∧ 16 + 64 = 80), BitVec.add_assoc]
  rfl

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
  have can : canonical launch.rip = true := by rw [rounds.pc]; exact (rounds.code.code 182 (by decide +kernel)).1
  have loop := runGroups_effect launch rounds.live rounds.index can 10 (by decide)
  have pc : (runGroups launch 10).rip = base + 1066#64 := by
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
  have launchPC : launch.rip = base + 182#64 := by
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


private noncomputable opaque assembleCompression {base auth s} (unpack : SHAUnpackMemory base auth s)
    (schedule : SchedulePlacement base auth 64 (unpackRun s 16)) (rounds : CoreRoundAccess base auth s) :
    CompressionPlacement base auth s :=
  ⟨seedSHAUnpack_fromMemory unpack, schedule, rounds.setup, rounds.rounds, rounds.feed⟩

structure CompressionAdmission (base : Val) (auth : Authority) (s : Cpu) : Prop where
  unpack : SHAUnpackMemory base auth s
  stackRead : ∀ j < 640, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + BitVec.ofNat 64 j)
  stackWrite : ∀ j < 640, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp + BitVec.ofNat 64 j)
  hashRead : ∀ j < 64, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  hashWrite : ∀ j < 64, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rdi + BitVec.ofNat 64 j)
  table : ∀ j < 640, canonical (base + 1136#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (base + 1136#64 + BitVec.ofNat 64 j)

structure CompressionAccess (base : Val) (auth : Authority) (s : Cpu) where
  placement : CompressionPlacement base auth s
  text : loaded blockImage base (compressorDigest s)

noncomputable def compressionAdmission {base auth s} (entry : CompressionAdmission base auth s) :
    CompressionAccess base auth s := by
  let expanded := expandedSchedule s
  have schedule := callerSHASchedule_core entry.unpack entry.stackRead entry.stackWrite
  have incoming : SHARoundSetupMemory base auth expanded :=
    ⟨schedule.pc, schedule.text, entry.unpack.code, schedule.live,
      fun j fit => by rw [show expanded.regs.get .rdi = _ from schedule.hash]; exact entry.hashRead j fit⟩
  have rounds := shaCoreRounds incoming entry.table
    (fun j fit => by rw [show expanded.regs.get .rsp = _ from schedule.stack]; exact entry.stackRead j fit)
    (fun j fit => by rw [show expanded.regs.get .rdi = _ from schedule.hash]; exact entry.hashWrite j fit)
  exact ⟨assembleCompression entry.unpack schedule.access rounds, rounds.text⟩

end Crypto.SHA512OneShot.X86_64
