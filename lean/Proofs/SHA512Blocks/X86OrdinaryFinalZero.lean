import Proofs.SHA512Blocks.X86OrdinaryFinalMarker

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 hiding zeroPrefix_effect zeroFinished
open Crypto.SHA512OneShot.X86_64 (ZeroInput zeroPrefix_effect)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsOtherText fragmentDataGrants_fromObservations
  observedDataGrants)

structure ZeroPlacement (base : Val) (auth : Authority) (s : Cpu) (first : Nat) : Prop where
  test : ∀ i, first + i ≤ 128 → RepairedFinalAccess base auth (zeroPrefix s i) finalZeroTest
  clear : ∀ i, first + i < 128 → RepairedFinalAccess base auth (zeroTested (zeroPrefix s i)) finalZeroByte

structure ZeroPadMemory (base : Val) (auth : Authority) (s : Cpu) (first : Nat) : Prop where
  text : loaded final base s
  code : CodeAuthority final base auth
  pc : s.rip = base + 40#64
  input : ZeroInput s first
  write : ∀ j, first ≤ j → j < 128 → canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem zeroTest_fromMemory {base auth s first} (entry : ZeroPadMemory base auth s first)
    (n : Nat) (fit : first + n ≤ 128) (text : loaded final base (zeroPrefix s n)) :
    RepairedFinalAccess base auth (zeroPrefix s n) finalZeroTest := by
  let current := zeroPrefix s n
  have view := zeroPrefix_effect s first entry.input n fit
  have step := zeroTest_effect current view.live (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  exact fragmentPlacement_fromText (off := 40) (by decide +kernel) (view.pc.trans entry.pc) text entry.code
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ step.live

set_option maxRecDepth 8192 in
private theorem zeroByte_fromMemory {base auth s first} (entry : ZeroPadMemory base auth s first)
    (n : Nat) (fit : first + n < 128) (text : loaded final base (zeroTested (zeroPrefix s n))) :
    RepairedFinalAccess base auth (zeroTested (zeroPrefix s n)) finalZeroByte := by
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
    loaded final base (zeroPrefix s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have test := zeroTest_fromMemory entry n (by omega) before
    have checked := fragment_keepsOtherText test entry.code before
    have byte := zeroByte_fromMemory entry n (by omega) checked
    exact fragment_keepsOtherText byte entry.code checked

theorem zeroPlacement_fromMemory {base auth s first} (entry : ZeroPadMemory base auth s first) : ZeroPlacement base auth s first := by
  refine ⟨fun n fit => zeroTest_fromMemory entry n fit (finalZero_keepsText entry n fit), ?_⟩
  intro n fit
  have before := finalZero_keepsText entry n (by omega)
  have test := zeroTest_fromMemory entry n (by omega) before
  exact zeroByte_fromMemory entry n fit (fragment_keepsOtherText test entry.code before)

set_option maxRecDepth 8192 in
theorem ordinaryZeroPadMemory {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    ZeroPadMemory (base + 496#64) (logicalAuthority base s m extent)
      (finalMarked (arbitraryFinalEntry s (ordinaryLength m))) (tailLength m + 1) := by
  let marked := finalMarked (arbitraryFinalEntry s (ordinaryLength m))
  have stage := ordinaryFinalMarked caller
  have dispatch := ordinaryFinalDispatch caller
  have entered : finalSaved (arbitraryFinalEntry s (ordinaryLength m)) =
      Crypto.Poly1305.X86_64.enteredCaller (arbitraryFinalEntry s (ordinaryLength m)) 8#64 4 :=
    Crypto.Poly1305.X86_64.caller_enter_execution _ _ _ dispatch.live
  have context : (finalSaved (arbitraryFinalEntry s (ordinaryLength m))).regs.get .rdi = s.regs.get .rsp - 264#64 := by
    rw [entered, (Crypto.Poly1305.X86_64.entered_caller_state (arbitraryFinalEntry s (ordinaryLength m)) 8#64 4).2.2.1,
      Regs.get_set_ne _ _ _ _ (by decide)]
    exact dispatch.context
  have whereAt : marked.regs.get .r12 = (callMemory base s extent).frame.base + 840#64 := by
    rw [show marked.regs.get .r12 = _ from stage.view.buffer, context, callerFrameAddress s 264 (by decide), BitVec.add_assoc]
    rfl
  refine ⟨stage.text, codeAuthority caller final 496 (by decide +kernel), stage.cursor, stage.zero, ?_⟩
  intro j _ fit
  rw [whereAt, BitVec.add_assoc, ← show BitVec.ofNat 64 840 = 840#64 from rfl, ← BitVec.ofNat_add]
  have inside := caller_region_contains_offset _ caller.memory.frameValid (840 + j)
    (by change 840 + j < 1032; omega)
  exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩

theorem ordinaryPaddingCount {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    paddingCount (ordinaryLength m) = 127 - tailLength m := by
  rw [paddingCount, ordinaryTailLength caller]

theorem zeroPadChecked {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) :
    ZeroPlacement (base + 496#64) (logicalAuthority base s m extent)
      (finalMarked (arbitraryFinalEntry s (ordinaryLength m))) (tailLength m + 1) :=
  zeroPlacement_fromMemory (ordinaryZeroPadMemory caller)

end Crypto.SHA512Blocks.X86_64.Caller
