import Proofs.Ed25519Verify.X86CompareReplay

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.Sign.X86_64 (seed_events)
open Native (Replay)

structure CompareRead (auth : Authority) (s : Cpu) : Prop where
  scratch : ∀ j < 32, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + BitVec.ofNat 64 j)
  signature : ∀ j < 32, canonical (s.regs.get .r12 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .r12 + BitVec.ofNat 64 j)

private theorem granted {auth : Authority} {base : Val}
    (area : ∀ j < 32, canonical (base + BitVec.ofNat 64 j) = true ∧ auth.readable (base + BitVec.ofNat 64 j))
    (off : Nat) (fit : off+8 ≤ 32) :
    ∀ a : DataAccess, a ∈ [⟨false, base + BitVec.ofNat 64 off, 8⟩] → ∀ p, DataByte a p →
      canonical p = true ∧ (if a.write then auth.writable p else auth.readable p) := by
  intro a found p hp
  rw [List.mem_singleton] at found
  subst a
  obtain ⟨j, bound, rfl⟩ := hp
  change j < 8 at bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact area _ (by omega)

private theorem CompareRead.preserve {auth s t value bytes} (r : CompareRead auth s)
    (shape : Accumulator s t value bytes) : CompareRead auth t :=
  ⟨by rw [shape.stack]; exact r.scratch, by rw [shape.signature]; exact r.signature⟩

private theorem first_grants {auth s} (r : CompareRead auth s) (live : s.ms = none) :
    observedDataGrants auth compareFirst s := by
  refine ⟨⟨[⟨false, s.regs.get .rsp + BitVec.ofNat 64 0, 8⟩], ?_, granted r.scratch 0 (by decide)⟩,
    ⟨[⟨false, s.regs.get .r12 + BitVec.ofNat 64 0, 8⟩], ?_, granted r.signature 0 (by decide)⟩, trivial⟩
  all_goals simp (config := {decide := true}) [compareFirst, loadWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset]
  change (step (loadWord .rax .rsp 0 4) s).regs.get .r12 = _
  rw [load_word_effect s .rax .rsp 0 4 live]
  exact Regs.get_set_ne _ .rax .r12 _ (by decide)


private theorem next_grants {auth s} (r : CompareRead auth s) (live : s.ms = none)
    (off : Nat) (fit : off+8 ≤ 32) :
    observedDataGrants auth (compareNext (BitVec.ofNat 64 off)) s := by
  refine ⟨⟨[⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩], ?_, granted r.scratch off fit⟩,
    ⟨[⟨false, s.regs.get .r12 + BitVec.ofNat 64 off, 8⟩], ?_, granted r.signature off fit⟩,
    ⟨[], rfl, by simp⟩, trivial⟩
  all_goals simp (config := {decide := true}) [compareNext, loadWord, fromReg,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset]
  change (step (loadWord .rcx .rsp (BitVec.ofNat 64 off) 5) s).regs.get .r12 = _
  rw [load_word_effect s .rcx .rsp _ 5 live]
  exact Regs.get_set_ne _ .rcx .r12 _ (by decide)


private theorem grants_append {auth : Authority} {a b : List Instr} {s : Cpu}
    (one : observedDataGrants auth a s) (two : observedDataGrants auth b (execute a s)) :
    observedDataGrants auth (a ++ b) s := by
  induction a generalizing s with
  | nil => exact two
  | cons i rest ih => exact ⟨one.1, ih one.2 two⟩

theorem comparison_replay {scope base s auth} (pc : s.rip = base + 440#64) (live : s.ms = none)
    (text : loaded image base s) (code : CodeAuthority image base auth)
    (rights : ScopedAuthority scope auth) (input : CompareRead auth s)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j)) :
    Replay scope s (blockObservation compareCode s) (execute compareCode s) := by
  have h₁ := first s live
  have h₂ := next _ 8 h₁.live
  have h₃ := next _ 16 h₂.live
  have g₁ := input.preserve h₁
  have g₂ := g₁.preserve h₂
  have g₃ := g₂.preserve h₃
  have data : observedDataGrants auth compareCode s := by
    unfold compareCode
    rw [List.append_assoc, List.append_assoc]
    exact grants_append (first_grants input live) (grants_append (next_grants g₁ h₁.live 8 (by decide))
      (grants_append (next_grants g₂ h₂.live 16 (by decide)) (next_grants g₃ h₃.live 24 (by decide))))
  obtain ⟨events, replay⟩ :=
    (fragmentPlacement_fromText compare_checked pc text code data (compared s live).live).replay
  exact (seed_events replay) ▸ Replay.ofSign (Crypto.Ed25519.Sign.X86_64.Replay.ofSeed replay rights owned)

#print axioms comparison_replay

end Crypto.Ed25519.Verify.X86_64
