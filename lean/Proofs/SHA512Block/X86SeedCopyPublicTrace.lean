import Proofs.SHA512Block.X86SeedCopyReplay
import Proofs.SHA512Block.X86BlockPublicReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

theorem seedReplay_append {decoder image base authority s t out code tail events rest}
    (first : MachineSeedReplay decoder image base authority s code events t)
    (last : MachineSeedReplay decoder image base authority t tail rest out) :
    MachineSeedReplay decoder image base authority s (code ++ tail) (events ++ rest) out := by
  induction first with
  | nil => exact last
  | step live fetch form reads rights _ ih => exact .step live fetch form reads rights (ih last)

private theorem seedReplay_observed {decoder image base authority s code}
    (p : MachineSeedAccess decoder image base authority s code) :
    MachineSeedReplay decoder image base authority s code (blockObservation code s) (run code s) := by
  induction p with
  | nil => exact .nil _
  | @next u i tail first suffix ih =>
    obtain ⟨⟨shape, eq⟩, _⟩ := Option.isSome_iff_exists.mp first.allowedForm
    have fetch := Crypto.X86_64.FieldReplay.fetch_loaded first.code first.site first.fits first.instruction
    simpa only [blockObservation, first.reads, Option.getD_some] using
      Crypto.X86_64.FieldReplay.Replay.step first.live fetch (.scalar ⟨shape, eq⟩) first.reads first.grants ih

theorem seedReplay_matched {decoder image base a b s t code}
    (ps : MachineSeedAccess decoder image base a s code)
    (pt : MachineSeedAccess decoder image base b t code)
    (same : blockObservation code s = blockObservation code t) :
    ∃ es, MachineSeedReplay decoder image base a s code es (run code s) ∧
      MachineSeedReplay decoder image base b t code es (run code t) :=
  ⟨_, seedReplay_observed ps, same.symm ▸ seedReplay_observed pt⟩

private theorem test_observed {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    blockObservation updateCopyTest s = blockObservation updateCopyTest t := by
  let test : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  have after (u : Cpu) (live : u.ms = none) : (step test u).rip = u.rip + 3#64 := by
    simp [test, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip, Cpu.setFlags]
  change [(s.rip, test, []), ((step test s).rip, _, [])] =
    [(t.rip, test, []), ((step test t).rip, _, [])]
  rw [after s ls, after t lt, pc]

structure SeedCopyPublicMatch (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  source : s.regs.get .rbp = t.regs.get .rbp
  dest : s.regs.get .rdi = t.regs.get .rdi

set_option maxRecDepth 8192 in
theorem seedCopyPrefix_linkedReplayPublic_count {base a b s t}
    (ps : SeedCopyPlacement base a s) (pt : SeedCopyPlacement base b t)
    (is : SeedCopyInput s) (it : SeedCopyInput t) (same : SeedCopyPublicMatch s t)
    (n : Nat) (bound : n ≤ 32) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (seedCopyPrefix s n) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (seedCopyPrefix t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, priorCount⟩ := ih (by omega)
    let u := seedCopyPrefix s n
    let v := seedCopyPrefix t n
    have us := seedCopyPrefix_effect s is n (by omega)
    have vt := seedCopyPrefix_effect t it n (by omega)
    have pc := us.pc.trans (same.pc.trans vt.pc.symm)
    obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched
      (ps.guard n (by omega)) (pt.guard n (by omega)) (test_observed pc us.live vt.live)
    have cu := copyTest_effect u us.live (by rw [us.pc]; exact is.exit)
    have cv := copyTest_effect v vt.live (by rw [vt.pc]; exact it.exit)
    have click : (copyTested u).rip = (copyTested v).rip := by rw [cu.pc, cv.pc, pc, us.left, vt.left]
    have source : (copyTested u).regs.get .rbp = (copyTested v).regs.get .rbp := by
      rw [cu.registers, cv.registers, us.source, vt.source, same.source]
    have dest : (copyTested u).regs.get .rdi = (copyTested v).regs.get .rdi := by
      rw [cu.registers, cv.registers, us.dest, vt.dest, same.dest]
    obtain ⟨copyEvents, copyS, copyT⟩ := seedReplay_matched
      (ps.data n (by omega)) (pt.data n (by omega))
      (updateCopy_observedMatch cu.live cv.live click source dest)
    have exitPC : (copyDataMoved u).rip = (copyDataMoved v).rip :=
      (updateCopy_effect (copyTested u) cu.live).pc.trans
        ((congrArg (· + 15#64) click).trans (updateCopy_effect (copyTested v) cv.live).pc.symm)
    have jumpObserved : blockObservation [updateCopyJump] (copyDataMoved u) =
        blockObservation [updateCopyJump] (copyDataMoved v) := by
      change [((copyDataMoved u).rip, updateCopyJump, [])] = [((copyDataMoved v).rip, updateCopyJump, [])]
      rw [exitPC]
    obtain ⟨jumpEvents, jumpS, jumpT⟩ := seedReplay_matched (ps.back n (by omega)) (pt.back n (by omega)) jumpObserved
    refine ⟨_, _, seedReplay_append prevS (seedReplay_append testS (seedReplay_append copyS jumpS)),
      seedReplay_append prevT (seedReplay_append testT (seedReplay_append copyT jumpT)), ?_⟩
    have cycleCount : testEvents.length + copyEvents.length + jumpEvents.length ≤ 16 := by
      rw [testS.event_count, copyS.event_count, jumpS.event_count]
      decide +kernel
    simp only [List.length_append]
    omega

set_option maxRecDepth 8192 in
theorem seedCopyPrefix_linkedReplayPublic {base a b s t}
    (ps : SeedCopyPlacement base a s) (pt : SeedCopyPlacement base b t)
    (is : SeedCopyInput s) (it : SeedCopyInput t) (same : SeedCopyPublicMatch s t)
    (n : Nat) (bound : n ≤ 32) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (seedCopyPrefix s n) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (seedCopyPrefix t n) := by
  obtain ⟨code, es, a', b', _⟩ := seedCopyPrefix_linkedReplayPublic_count ps pt is it same n bound
  exact ⟨code, es, a', b'⟩

theorem seedCopyDone_linkedReplayPublic_count {base a b s t}
    (ps : SeedCopyPlacement base a s) (pt : SeedCopyPlacement base b t)
    (is : SeedCopyInput s) (it : SeedCopyInput t) (same : SeedCopyPublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (seedCopyDone s) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (seedCopyDone t) ∧ es.length ≤ 528 := by
  obtain ⟨_, _, bodyS, bodyT, bodyCount⟩ := seedCopyPrefix_linkedReplayPublic_count ps pt is it same 32 (by decide)
  have us := seedCopyPrefix_effect s is 32 (by decide)
  have vt := seedCopyPrefix_effect t it 32 (by decide)
  have pc := us.pc.trans (same.pc.trans vt.pc.symm)
  obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched (ps.guard 32 (by decide)) (pt.guard 32 (by decide))
    (test_observed pc us.live vt.live)
  refine ⟨_, _, seedReplay_append bodyS testS, seedReplay_append bodyT testT, ?_⟩
  have lastCount : testEvents.length ≤ 16 := by rw [testS.event_count]; decide +kernel
  simp only [List.length_append]
  omega

theorem seedCopyDone_linkedReplayPublic {base a b s t}
    (ps : SeedCopyPlacement base a s) (pt : SeedCopyPlacement base b t)
    (is : SeedCopyInput s) (it : SeedCopyInput t) (same : SeedCopyPublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (seedCopyDone s) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (seedCopyDone t) := by
  obtain ⟨code, es, a', b', _⟩ := seedCopyDone_linkedReplayPublic_count ps pt is it same
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
