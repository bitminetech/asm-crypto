import Proofs.Ed25519PublicKey.X86CallerSHAFinalMarker

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)

structure SHAZeroPadMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 40#64
  input : SeedZeroInput s
  write : ∀ j, 33 ≤ j → j < 128 → canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .r12 + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem zeroTest_fromMemory {base auth s} (entry : SHAZeroPadMemory base auth s)
    (n : Nat) (fit : n ≤ 95) (text : loaded finalImage base (zeroPrefix s n)) :
    FinalAccess base auth (zeroPrefix s n) finalZeroTest := by
  let current := zeroPrefix s n
  have view := zeroPrefix_effect s entry.input n fit
  have step := zeroTest_effect current view.live (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  exact fragmentPlacement_fromText (off := 40) (by decide +kernel) (view.pc.trans entry.pc) text entry.code
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ step.live

set_option maxRecDepth 8192 in
private theorem zeroByte_fromMemory {base auth s} (entry : SHAZeroPadMemory base auth s)
    (n : Nat) (fit : n < 95) (text : loaded finalImage base (zeroTested (zeroPrefix s n))) :
    FinalAccess base auth (zeroTested (zeroPrefix s n)) finalZeroByte := by
  let current := zeroPrefix s n
  let checked := zeroTested current
  have view := zeroPrefix_effect s entry.input n (by omega)
  have test := zeroTest_effect current view.live (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  have more : (current.regs.get .rcx).toNat < 128 := by
    rw [show current.regs.get .rcx = _ from view.index, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 33 + n < 2 ^ 64)]
    omega
  have pc : checked.rip = base + 49#64 := by
    rw [show checked.rip = _ from test.pc, if_pos more, show current.rip = _ from view.pc, entry.pc, BitVec.add_assoc]
    rfl
  have ptr : checked.regs.get .r12 + checked.regs.get .rcx = s.regs.get .r12 + BitVec.ofNat 64 (33 + n) := by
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
      simpa [ptr] using entry.write (33 + n) (by omega) (by omega)
  have next := zeroIteration_effect current view.live more
    (by rw [show current.rip = _ from view.pc]; exact entry.input.head)
    (by rw [show current.rip = _ from view.pc]; exact entry.input.tail)
  exact fragmentPlacement_fromText (off := 49) (by decide +kernel) pc text entry.code data next.live

set_option maxRecDepth 8192 in
theorem finalZero_keepsText {base auth s} (entry : SHAZeroPadMemory base auth s) (n : Nat) (fit : n ≤ 95) :
    loaded finalImage base (zeroPrefix s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have test := zeroTest_fromMemory entry n (by omega) before
    have checked := fragment_keepsText test entry.code before
    have byte := zeroByte_fromMemory entry n (by omega) checked
    exact fragment_keepsText byte entry.code checked

theorem finalZero_fromMemory {base auth s} (entry : SHAZeroPadMemory base auth s) : SeedZeroPlacement base auth s := by
  refine ⟨fun n fit => zeroTest_fromMemory entry n fit (finalZero_keepsText entry n fit), ?_⟩
  intro n fit
  have before := finalZero_keepsText entry n (by omega)
  have test := zeroTest_fromMemory entry n (by omega) before
  exact zeroByte_fromMemory entry n fit (fragment_keepsText test entry.code before)

end Crypto.Ed25519.PublicKey.X86_64
