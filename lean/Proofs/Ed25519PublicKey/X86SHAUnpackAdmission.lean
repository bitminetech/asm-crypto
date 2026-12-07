import Proofs.Ed25519PublicKey.X86SharedSHAFragment

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

structure SHAUnpackMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  origin : s.rip = base + 39#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  ready : UnpackInput s
  read : ∀ j < 128, canonical (s.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsi + BitVec.ofNat 64 j)
  write : ∀ j < 128, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp + BitVec.ofNat 64 j)

private theorem unpackIndex (n : Nat) : BitVec.ofNat 64 n * 8#64 = wordOffset n := by
  rw [wordOffset, Nat.mul_comm 8 n, BitVec.ofNat_mul]

private theorem unpack_step_ready {base auth s} (entry : SHAUnpackMemory base auth s) (n : Nat) (fit : n < 16)
    (text : loaded blockImage base (unpackRun s n)) :
    MachineSeedAccess decodeChunk blockImage base auth (unpackRun s n) unpackWord ∧
    MachineSeedAccess decodeChunk blockImage base auth (run unpackWord (unpackRun s n)) unpackWordLatch := by
  let mid := unpackRun s n
  let next := run unpackWord mid
  have cursor := unpackRun_effect s entry.ready n (by omega)
  have word := unpackWord_effect mid cursor.ready
  have pc : mid.rip = base + 39#64 := by
    rw [show mid.rip = _ from cursor.pc, if_neg (by omega), BitVec.add_zero]
    exact entry.origin
  have src : readAddress mid = s.regs.get .rsi + wordOffset n := by
    rw [indexed_read, show mid.regs.get .rsi = _ from cursor.source, show mid.regs.get .rbp = _ from cursor.index, unpackIndex]
  have dst : writeAddress mid = s.regs.get .rsp + wordOffset n := by
    rw [indexed_write, show mid.regs.get .rsp = _ from cursor.stack, show mid.regs.get .rbp = _ from cursor.index, unpackIndex]
  have data : observedDataGrants auth unpackWord mid := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [unpackWord, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation unpackWord mid).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [unpackWord_observed mid cursor.ready] at listed
      change a ∈ [⟨false, readAddress mid, 8⟩, ⟨true, writeAddress mid, 8⟩] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain ⟨j, small, eq⟩ := byte
      subst p
      rcases listed with rfl | rfl
      · change canonical (readAddress mid + BitVec.ofNat 64 j) = true ∧ auth.readable _
        rw [src, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.read _ (by change j < 8 at small; omega)
      · change canonical (writeAddress mid + BitVec.ofNat 64 j) = true ∧ auth.writable _
        rw [dst, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact entry.write _ (by change j < 8 at small; omega)
  have body : MachineSeedAccess decodeChunk blockImage base auth mid unpackWord :=
    fragmentPlacement_fromText (off := 39) (by decide +kernel) pc text entry.code data word.live
  have latchPC : next.rip = base + 50#64 := by
    rw [show next.rip = _ from word.pc, pc, BitVec.add_assoc]
    rfl
  have back : canonical (next.rip + 9#64 + (-20#64)) = true := by
    rw [latchPC, BitVec.add_assoc, BitVec.add_assoc]
    exact entry.origin ▸ entry.ready.canonicalEntry
  have branch := indexLatch_effect next word.live 16#64 (-20#64) back
  have latch : MachineSeedAccess decodeChunk blockImage base auth next unpackWordLatch :=
    fragmentPlacement_fromText (off := 50) (by decide +kernel) latchPC
      (fragment_keepsText body entry.code text) entry.code
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
      (unpackLatch_same.symm ▸ branch.2.2.1)
  exact ⟨body, latch⟩

theorem unpack_keepsText {base auth s} (entry : SHAUnpackMemory base auth s) (n : Nat) (fit : n ≤ 16) :
    loaded blockImage base (unpackRun s n) := by
  induction n with
  | zero => exact entry.text
  | succ n ih =>
    have loaded := ih (by omega)
    have step := unpack_step_ready entry n (by omega) loaded
    exact fragment_keepsText step.2 entry.code (fragment_keepsText step.1 entry.code loaded)

theorem seedSHAUnpack_fromMemory {base auth s} (entry : SHAUnpackMemory base auth s) (i : Nat) (fit : i < 16) :
    FragmentPlacement base auth (unpackRun s i) unpackWord ∧
      FragmentPlacement base auth (run unpackWord (unpackRun s i)) unpackWordLatch := by
  have access := unpack_step_ready entry i fit (unpack_keepsText entry i (by omega))
  exact ⟨compressorFragment access.1, compressorFragment access.2⟩

end Crypto.Ed25519.PublicKey.X86_64
