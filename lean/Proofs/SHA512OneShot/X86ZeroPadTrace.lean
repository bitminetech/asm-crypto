import Proofs.SHA512OneShot.X86ZeroPad
import Proofs.Ed25519PublicKey.X86SHAZeroPadAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 hiding zeroPrefix_effect zeroFinished
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsText fragmentDataGrants_fromObservations
  observedDataGrants)

structure ZeroPlacement (base : Val) (auth : Authority) (s : Cpu) (first : Nat) : Prop where
  test : ∀ i, first + i ≤ 128 → FinalAccess base auth (zeroPrefix s i) finalZeroTest
  clear : ∀ i, first + i < 128 → FinalAccess base auth (zeroTested (zeroPrefix s i)) finalZeroByte

structure ZeroPadMemory (base : Val) (auth : Authority) (s : Cpu) (first : Nat) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 40#64
  input : ZeroInput s first
  write : ∀ j, first ≤ j → j < 128 → canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem zeroTest_fromMemory {base auth s first} (entry : ZeroPadMemory base auth s first)
    (n : Nat) (fit : first + n ≤ 128) (text : loaded finalImage base (zeroPrefix s n)) :
    FinalAccess base auth (zeroPrefix s n) finalZeroTest := by
  let current := zeroPrefix s n
  have view := zeroPrefix_effect s first entry.input n fit
  have step := zeroTest_effect current view.live (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  exact fragmentPlacement_fromText (off := 40) (by decide +kernel) (view.pc.trans entry.pc) text entry.code
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ step.live

set_option maxRecDepth 8192 in
private theorem zeroByte_fromMemory {base auth s first} (entry : ZeroPadMemory base auth s first)
    (n : Nat) (fit : first + n < 128) (text : loaded finalImage base (zeroTested (zeroPrefix s n))) :
    FinalAccess base auth (zeroTested (zeroPrefix s n)) finalZeroByte := by
  let current := zeroPrefix s n
  let checked := zeroTested current
  have view := zeroPrefix_effect s first entry.input n (by omega)
  have test := zeroTest_effect current view.live (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  have more : (current.regs.get .rcx).toNat < 128 := by
    rw [show current.regs.get .rcx = _ from view.index, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : first + n < 2 ^ 64)]
    omega
  have pc : checked.rip = base + 49#64 := by
    rw [show checked.rip = _ from test.pc, if_pos more, show current.rip = _ from view.pc, entry.pc, BitVec.add_assoc]
    rfl
  have ptr : checked.regs.get .r12 + checked.regs.get .rcx = s.regs.get .r12 + BitVec.ofNat 64 (first + n) := by
    rw [show checked.regs = _ from test.regs, show current.regs.get .r12 = _ from view.buffer,
      show current.regs.get .rcx = _ from view.index]
  have data : observedDataGrants auth finalZeroByte checked := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalZeroByte, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have one : a ∈ (blockObservation finalZeroByte checked).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [zeroByte_observed checked test.live] at one
      change a ∈ [⟨true, checked.regs.get .r12 + checked.regs.get .rcx, 1⟩] at one
      rw [List.mem_singleton] at one
      subst a
      obtain ⟨j, within, address⟩ := byte
      change j < 1 at within
      have zero : j = 0 := by omega
      subst j
      subst p
      simpa [ptr] using entry.write (first + n) (by omega) (by omega)
  have next := zeroIteration_effect current view.live more
    (by rw [show current.rip = _ from view.pc]; exact entry.input.head)
    (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  exact fragmentPlacement_fromText (off := 49) (by decide +kernel) pc text entry.code data next.live

set_option maxRecDepth 8192 in
theorem finalZero_keepsText {base auth s first} (entry : ZeroPadMemory base auth s first) (n : Nat) (fit : first + n ≤ 128) :
    loaded finalImage base (zeroPrefix s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have test := zeroTest_fromMemory entry n (by omega) before
    have checked := fragment_keepsText test entry.code before
    have byte := zeroByte_fromMemory entry n (by omega) checked
    exact fragment_keepsText byte entry.code checked

theorem zeroPlacement_fromMemory {base auth s first} (entry : ZeroPadMemory base auth s first) : ZeroPlacement base auth s first := by
  refine ⟨fun n fit => zeroTest_fromMemory entry n fit (finalZero_keepsText entry n fit), ?_⟩
  intro n fit
  have before := finalZero_keepsText entry n (by omega)
  have test := zeroTest_fromMemory entry n (by omega) before
  exact zeroByte_fromMemory entry n fit (fragment_keepsText test entry.code before)

set_option maxRecDepth 8192 in
theorem zeroPrefix_linkedReplayPublic_count {base a b s t first}
    (ps : ZeroPlacement base a s first) (pt : ZeroPlacement base b t first)
    (is : ZeroInput s first) (it : ZeroInput t first) (pc : s.rip = t.rip)
    (buffer : s.regs.get .r12 = t.regs.get .r12) (n : Nat) (bound : first + n ≤ 128) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (zeroPrefix s n) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (zeroPrefix t n) ∧ es.length ≤ n * 16 := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    obtain ⟨_, _, prevS, prevT, priorCount⟩ := ih (by omega)
    let u := zeroPrefix s n
    let v := zeroPrefix t n
    have us := zeroPrefix_effect s first is n (by omega)
    have vt := zeroPrefix_effect t first it n (by omega)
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

theorem zeroFinished_linkedReplayPublic_count {base a b s t first}
    (ps : ZeroPlacement base a s first) (pt : ZeroPlacement base b t first)
    (is : ZeroInput s first) (it : ZeroInput t first) (pc : s.rip = t.rip)
    (fit : first ≤ 128) (buffer : s.regs.get .r12 = t.regs.get .r12) :
    ∃ code es, MachineSeedReplay seedDecode finalImage base a s code es (zeroFinished s first) ∧
      MachineSeedReplay seedDecode finalImage base b t code es (zeroFinished t first) ∧ es.length ≤ 2064 := by
  obtain ⟨_, _, bodyS, bodyT, bodyCount⟩ := zeroPrefix_linkedReplayPublic_count ps pt is it pc buffer (128 - first) (by omega)
  have ls := zeroPrefix_effect s first is (128 - first) (by omega)
  have lt := zeroPrefix_effect t first it (128 - first) (by omega)
  obtain ⟨testEvents, testS, testT⟩ := seedReplay_matched (ps.test (128 - first) (by omega)) (pt.test (128 - first) (by omega))
    (zeroTest_observedMatch ls.live lt.live (ls.pc.trans (pc.trans lt.pc.symm)))
  refine ⟨_, _, seedReplay_append bodyS testS, seedReplay_append bodyT testT, ?_⟩
  have lastCount : testEvents.length ≤ 16 := by rw [testS.event_count]; decide +kernel
  simp only [List.length_append]
  omega

end Crypto.SHA512OneShot.X86_64
