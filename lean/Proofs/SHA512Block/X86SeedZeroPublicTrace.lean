import Proofs.SHA512Block.X86SeedFinalPrelude
import Proofs.SHA512Block.X86SeedCopyPublicTrace

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

set_option maxRecDepth 8192 in
theorem zeroPrefix_linkedReplayPublic_count {base a b s t}
    (ps : SeedZeroPlacement base a s) (pt : SeedZeroPlacement base b t)
    (is : SeedZeroInput s) (it : SeedZeroInput t) (pc : s.rip = t.rip)
    (buffer : s.regs.get .r12 = t.regs.get .r12) (n : Nat) (bound : n ≤ 95) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (zeroPrefix s n) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (zeroPrefix t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, priorCount⟩ := ih (by omega)
    let u := zeroPrefix s n
    let v := zeroPrefix t n
    have us := zeroPrefix_effect s is n (by omega)
    have vt := zeroPrefix_effect t it n (by omega)
    have line := us.pc.trans (pc.trans vt.pc.symm)
    obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched
      (ps.test n (by omega)) (pt.test n (by omega)) (zeroTest_observedMatch us.live vt.live line)
    have afterS := zeroTest_effect u us.live (by rw [us.pc]; exact is.tail)
    have afterT := zeroTest_effect v vt.live (by rw [vt.pc]; exact it.tail)
    have index : u.regs.get .rcx = v.regs.get .rcx := us.index.trans vt.index.symm
    have address : (zeroTested u).rip = (zeroTested v).rip := by rw [afterS.pc, afterT.pc, line, index]
    have counter : (zeroTested u).regs.get .rcx = (zeroTested v).regs.get .rcx := by
      rw [afterS.regs, afterT.regs, index]
    have ptr : (zeroTested u).regs.get .r12 = (zeroTested v).regs.get .r12 := by
      rw [afterS.regs, afterT.regs, us.buffer, vt.buffer, buffer]
    obtain ⟨writeEvents, writeS, writeT⟩ := seedReplay_matched (ps.clear n (by omega)) (pt.clear n (by omega))
      (zeroByte_observedMatch afterS.live afterT.live address ptr counter)
    refine ⟨_, _, seedReplay_append prevS (seedReplay_append testS writeS),
      seedReplay_append prevT (seedReplay_append testT writeT), ?_⟩
    have testCount : testEvents.length ≤ 8 := by rw [testS.event_count]; decide +kernel
    have writeCount : writeEvents.length ≤ 8 := by rw [writeS.event_count]; decide +kernel
    simp only [List.length_append]
    omega

set_option maxRecDepth 8192 in
theorem zeroPrefix_linkedReplayPublic {base a b s t}
    (ps : SeedZeroPlacement base a s) (pt : SeedZeroPlacement base b t)
    (is : SeedZeroInput s) (it : SeedZeroInput t) (pc : s.rip = t.rip)
    (buffer : s.regs.get .r12 = t.regs.get .r12) (n : Nat) (bound : n ≤ 95) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (zeroPrefix s n) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (zeroPrefix t n) := by
  obtain ⟨code, es, a', b', _⟩ := zeroPrefix_linkedReplayPublic_count ps pt is it pc buffer n bound
  exact ⟨code, es, a', b'⟩

theorem zeroFinished_linkedReplayPublic_count {base a b s t}
    (ps : SeedZeroPlacement base a s) (pt : SeedZeroPlacement base b t)
    (is : SeedZeroInput s) (it : SeedZeroInput t) (pc : s.rip = t.rip)
    (buffer : s.regs.get .r12 = t.regs.get .r12) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (zeroFinished s) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (zeroFinished t) ∧ es.length ≤ 1536 := by
  obtain ⟨_, _, bodyS, bodyT, bodyCount⟩ := zeroPrefix_linkedReplayPublic_count ps pt is it pc buffer 95 (by decide)
  have ls := zeroPrefix_effect s is 95 (by decide)
  have lt := zeroPrefix_effect t it 95 (by decide)
  obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched (ps.test 95 (by decide)) (pt.test 95 (by decide))
    (zeroTest_observedMatch ls.live lt.live (ls.pc.trans (pc.trans lt.pc.symm)))
  refine ⟨_, _, seedReplay_append bodyS testS, seedReplay_append bodyT testT, ?_⟩
  have lastCount : testEvents.length ≤ 16 := by rw [testS.event_count]; decide +kernel
  simp only [List.length_append]
  omega

theorem zeroFinished_linkedReplayPublic {base a b s t}
    (ps : SeedZeroPlacement base a s) (pt : SeedZeroPlacement base b t)
    (is : SeedZeroInput s) (it : SeedZeroInput t) (pc : s.rip = t.rip)
    (buffer : s.regs.get .r12 = t.regs.get .r12) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (zeroFinished s) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (zeroFinished t) := by
  obtain ⟨code, es, a', b', _⟩ := zeroFinished_linkedReplayPublic_count ps pt is it pc buffer
  exact ⟨code, es, a', b'⟩

end Crypto.SHA512Block.X86_64
