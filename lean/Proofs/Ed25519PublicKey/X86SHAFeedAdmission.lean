import Proofs.Ed25519PublicKey.X86SHARoundsAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (DataAccess)

structure SHAFeedMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 1066#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  read : ∀ j < 64, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + BitVec.ofNat 64 j)
  write : ∀ j < 64, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rdi + BitVec.ofNat 64 j)

private def feedOffset (i : Nat) := 1066 + (if i = 0 then 0 else 4 * i - 1)

set_option maxRecDepth 8192 in
private theorem seedSHAFeed_step {base auth s} (entry : SHAFeedMemory base auth s) (i : Fin 8)
    (text : loaded blockImage base (feedForward s i.val)) :
    MachineSeedAccess decodeChunk blockImage base auth (feedForward s i.val) [digestAdd i.val] := by
  let before := feedForward s i.val
  have view := feedForward_effect s entry.live i.val (by omega)
  have after := feedForward_effect s entry.live (i.val + 1) (by omega)
  have pc : before.rip = base + BitVec.ofNat 64 (feedOffset i.val) := by
    rw [show before.rip = _ from feedForward_pc s entry.live i.val (by omega), entry.pc,
      feedOffset, BitVec.ofNat_add, BitVec.add_assoc]
  let data : List DataAccess := [⟨false, digestWordAddress before i.val, 8⟩, ⟨true, digestWordAddress before i.val, 8⟩]
  have actual : Crypto.BlsFpNeg.X86_64.localAccesses before (digestAdd i.val) = some data := by
    simp [data, digestAdd, digestWordAddress, hashAddress, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  have grants : observedDataGrants auth [digestAdd i.val] before := by
    refine ⟨⟨data, actual, ?_⟩, trivial⟩
    intro a member p hp
    simp only [data, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨j, fit, eq⟩ := hp
    subst p
    rcases member with rfl | rfl
    · change j < 8 at fit
      change canonical (digestWordAddress before i.val + BitVec.ofNat 64 j) = true ∧ auth.readable _
      rw [digestWordAddress, hashAddress, show before.regs = _ from view.1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.read _ (by have := i.isLt; omega)
    · change j < 8 at fit
      change canonical (digestWordAddress before i.val + BitVec.ofNat 64 j) = true ∧ auth.writable _
      rw [digestWordAddress, hashAddress, show before.regs = _ from view.1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.write _ (by have := i.isLt; omega)
  have checked : ∀ n : Fin 8, checkedFragment decodeChunk blockImage (feedOffset n.val) [digestAdd n.val] = true := by
    decide +kernel
  exact fragmentPlacement_fromText (off := feedOffset i.val) (checked i) pc text entry.code grants after.2.1

structure SHAFeedAccess (base : Val) (auth : Authority) (s : Cpu) where
  placement : ∀ i < 8, ParcelPlacement base auth (feedForward s i) (digestAdd i)
  text : loaded blockImage base (feedForward s 8)

set_option maxRecDepth 8192 in
noncomputable def seedSHAFeed_fromMemory {base auth s} (entry : SHAFeedMemory base auth s) : SHAFeedAccess base auth s := by
  have text (n : Nat) (fit : n ≤ 8) : loaded blockImage base (feedForward s n) := by
    induction n with
    | zero => exact entry.text
    | succ n ih =>
      have before := ih (by omega)
      exact fragment_keepsText (seedSHAFeed_step entry ⟨n, by omega⟩ before) entry.code before
  refine ⟨?_, text 8 (by decide)⟩
  intro i fit
  apply Classical.choice
  cases compressorFragment (seedSHAFeed_step entry ⟨i, fit⟩ (text i (by omega))) with
  | next first rest => exact ⟨first⟩

end Crypto.Ed25519.PublicKey.X86_64
