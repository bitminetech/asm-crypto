import Proofs.SHA512OneShot.X86TailCopyTrace
import Proofs.Ed25519PublicKey.X86SHAUpdateControlAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsText observedDataGrants)

structure TailCopyMemory (base : Val) (auth : Authority) (s : Cpu) (total : Nat) : Prop where
  text : loaded updateImage base s
  code : CodeAuthority updateImage base auth
  pc : s.rip = base + 167#64
  input : CopyInput s total
  readable : ∀ j < total, canonical (s.regs.get .rbp + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rbp + BitVec.ofNat 64 j)
  writable : ∀ j < total, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rdi + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
private theorem copyGuard_fromMemory {base auth s total} (entry : TailCopyMemory base auth s total)
    (n : Nat) (limit : n ≤ total) (text : loaded updateImage base (copyPrefix s n)) :
    UpdateAccess base auth (copyPrefix s n) updateCopyTest := by
  let mid := copyPrefix s n
  have ready := copyPrefix_effect s total entry.input n limit
  have test := copyTest_effect mid ready.live (by rw [show mid.rip = _ from ready.pc]; exact entry.input.exit)
  exact fragmentPlacement_fromText (off := 167) (by decide +kernel) (ready.pc.trans entry.pc)
    text entry.code ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ test.live

set_option maxRecDepth 8192 in
private theorem copyStep_fromMemory {base auth s total} (entry : TailCopyMemory base auth s total)
    (n : Nat) (limit : n < total) (text : loaded updateImage base (copyTested (copyPrefix s n))) :
    UpdateAccess base auth (copyTested (copyPrefix s n)) updateCopyData ∧
      UpdateAccess base auth (copyDataMoved (copyPrefix s n)) [updateCopyJump] := by
  let mid := copyPrefix s n
  let tested := copyTested mid
  let moved := copyDataMoved mid
  have ready := copyPrefix_effect s total entry.input n (by omega)
  have test := copyTest_effect mid ready.live (by rw [show mid.rip = _ from ready.pc]; exact entry.input.exit)
  have more : mid.regs.get .rcx ≠ 0#64 := by
    rw [show mid.regs.get .rcx = _ from ready.left]
    intro zero
    have equal : BitVec.ofNat 64 total = BitVec.ofNat 64 n := by
      rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 total) (BitVec.ofNat 64 n), zero, BitVec.zero_add]
    have value := congrArg BitVec.toNat equal
    have fit := entry.input.fits
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total < 2^64),
      Nat.mod_eq_of_lt (by omega : n < 2^64)] at value
    omega
  have ptr : tested.rip = base + 172#64 := by
    rw [show tested.rip = _ from test.pc, if_neg more, show mid.rip = _ from ready.pc,
      entry.pc, BitVec.add_assoc]
    rfl
  have src : tested.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 n := by
    rw [show tested.regs = _ from test.registers]; exact ready.source
  have dst : tested.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 n := by
    rw [show tested.regs = _ from test.registers]; exact ready.dest
  have testedLive : tested.ms = none := test.live
  have loadGrants : observedDataGrants auth updateCopyData tested := by
    refine ⟨⟨[⟨false, tested.regs.get .rbp, 1⟩], ?_, ?_⟩, ⟨[⟨true, tested.regs.get .rdi, 1⟩], ?_, ?_⟩,
      ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        updateCopyLoad, Ea.addr, Ea.offset]
    · intro a row p byte
      rw [List.mem_singleton] at row
      subst a
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      change j < 1 at fit
      have zero : j = 0 := by omega
      subst j
      change canonical (tested.regs.get .rbp + 0#64) = true ∧ auth.readable _
      rw [BitVec.add_zero, src]
      exact entry.readable n limit
    · simp [Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        updateCopyStore, updateCopyLoad, step, Cpu.stopped, testedLive, Cpu.setReg, Cpu.getReg,
        Cpu.readOperand, Cpu.readMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get_set_ne]
    · intro a row p byte
      rw [List.mem_singleton] at row
      subst a
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      change j < 1 at fit
      have zero : j = 0 := by omega
      subst j
      change canonical (tested.regs.get .rdi + 0#64) = true ∧ auth.writable _
      rw [BitVec.add_zero, dst]
      exact entry.writable n limit
  have effects := updateCopy_effect tested test.live
  have copy : UpdateAccess base auth tested updateCopyData :=
    fragmentPlacement_fromText (off := 172) (by decide +kernel) ptr text entry.code loadGrants effects.live
  have movedPC : moved.rip = base + 187#64 := by
    rw [show moved.rip = _ from effects.pc, ptr, BitVec.add_assoc]
    rfl
  have back := copyIteration_effect mid ready.live more
    (by rw [show mid.rip = _ from ready.pc]; exact entry.input.code)
    (by rw [show mid.rip = _ from ready.pc]; exact entry.input.exit)
  exact ⟨copy, fragmentPlacement_fromText (off := 187) (by decide +kernel) movedPC
    (fragment_keepsText copy entry.code text) entry.code ⟨⟨[], rfl, by simp⟩, trivial⟩ back.live⟩

set_option maxRecDepth 8192 in
theorem copyPrefix_keepsText {base auth s total} (entry : TailCopyMemory base auth s total)
    (n : Nat) (limit : n ≤ total) : loaded updateImage base (copyPrefix s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have before := ih (by omega)
    have guard := copyGuard_fromMemory entry n (by omega) before
    have tested := fragment_keepsText guard entry.code before
    have move := copyStep_fromMemory entry n (by omega) tested
    have moved := fragment_keepsText move.1 entry.code tested
    exact fragment_keepsText move.2 entry.code moved

set_option maxRecDepth 8192 in
theorem copyPlacement {base auth s total} (entry : TailCopyMemory base auth s total) :
    CopyPlacement base auth s total := by
  have text := copyPrefix_keepsText entry
  refine ⟨fun n fit => copyGuard_fromMemory entry n fit (text n fit), ?_, ?_⟩
  · intro n fit
    have before := text n (by omega)
    have guard := copyGuard_fromMemory entry n (by omega) before
    exact (copyStep_fromMemory entry n fit (fragment_keepsText guard entry.code before)).1
  · intro n fit
    have before := text n (by omega)
    have guard := copyGuard_fromMemory entry n (by omega) before
    exact (copyStep_fromMemory entry n fit (fragment_keepsText guard entry.code before)).2

end Crypto.SHA512OneShot.X86_64
