import Proofs.SHA512OneShot.X86TailCopy
import Proofs.SHA512Block.X86SeedCopyPublicTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (Event)

structure CopyPlacement (base : Val) (authority : Authority) (s : Cpu) (total : Nat) : Prop where
  guard : ∀ i ≤ total, UpdateAccess base authority (copyPrefix s i) updateCopyTest
  data : ∀ i < total, UpdateAccess base authority (copyTested (copyPrefix s i)) updateCopyData
  back : ∀ i < total, UpdateAccess base authority (copyDataMoved (copyPrefix s i)) [updateCopyJump]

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
theorem copyPrefix_linkedReplayPublic_count {base a b s t}
    (total : Nat) (ps : CopyPlacement base a s total) (pt : CopyPlacement base b t total)
    (is : CopyInput s total) (it : CopyInput t total) (same : SeedCopyPublicMatch s t)
    (n : Nat) (bound : n ≤ total) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (copyPrefix s n) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (copyPrefix t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, priorCount⟩ := ih (by omega)
    let u := copyPrefix s n
    let v := copyPrefix t n
    have us := copyPrefix_effect s total is n (by omega)
    have vt := copyPrefix_effect t total it n (by omega)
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
theorem copyPrefix_linkedReplayPublic {base a b s t}
    (total : Nat) (ps : CopyPlacement base a s total) (pt : CopyPlacement base b t total)
    (is : CopyInput s total) (it : CopyInput t total) (same : SeedCopyPublicMatch s t)
    (n : Nat) (bound : n ≤ total) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (copyPrefix s n) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (copyPrefix t n) := by
  obtain ⟨code, es, a', b', _⟩ := copyPrefix_linkedReplayPublic_count total ps pt is it same n bound
  exact ⟨code, es, a', b'⟩

theorem copyDone_linkedReplayPublic_count {base a b s t}
    (total : Nat) (ps : CopyPlacement base a s total) (pt : CopyPlacement base b t total)
    (is : CopyInput s total) (it : CopyInput t total) (same : SeedCopyPublicMatch s t) :
    ∃ code es, MachineSeedReplay seedDecode updateImage base a s code es (copyDone s total) ∧
      MachineSeedReplay seedDecode updateImage base b t code es (copyDone t total) ∧ es.length ≤ total * 16 + 16 := by
  obtain ⟨_, _, bodyS, bodyT, bodyCount⟩ := copyPrefix_linkedReplayPublic_count total ps pt is it same total (by omega)
  have us := copyPrefix_effect s total is total (by omega)
  have vt := copyPrefix_effect t total it total (by omega)
  have pc := us.pc.trans (same.pc.trans vt.pc.symm)
  obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched (ps.guard total (by omega)) (pt.guard total (by omega))
    (test_observed pc us.live vt.live)
  refine ⟨_, _, seedReplay_append bodyS testS, seedReplay_append bodyT testT, ?_⟩
  have lastCount : testEvents.length ≤ 16 := by rw [testS.event_count]; decide +kernel
  simp only [List.length_append]
  omega

end Crypto.SHA512OneShot.X86_64
