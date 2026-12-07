import Proofs.Ed25519PublicKey.X86SHARoundSetupAdmission
import Proofs.SHA512Block.X86RoundsPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

private def roundOffset (n : Nat) : Nat :=
  182 + (((List.range n).map fun i => ((groupRound i).map Prod.snd).sum).sum)

structure SHARoundsMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 182#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  index : s.regs.get .rbp = 0#64
  schedule : ∀ j < 640, canonical (s.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rsp + BitVec.ofNat 64 j)
  table : ∀ j < 640, canonical (s.regs.get .rcx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rcx + BitVec.ofNat 64 j)

private theorem forms_all (u : Cpu) (ops : List (RoundOp × Nat)) :
    ∀ op ∈ instructions ops, (Crypto.BlsFpNeg.X86_64.localAccesses u op).isSome = true := by
  intro op member
  obtain ⟨⟨r, len⟩, pair, rfl⟩ := List.mem_map.mp member
  cases r with
  | move | rotate | addIndexed => rfl
  | binary k => cases k <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private theorem shaRound_nativeAccess {base auth s} (entry : SHARoundsMemory base auth s)
    (g : Fin 10) (r : Fin 8) (txt : loaded blockImage base (eightRoundRun (runGroups s g.val) r.val)) :
    MachineSeedAccess decodeChunk blockImage base auth (eightRoundRun (runGroups s g.val) r.val)
      (instructions (groupRound r.val)) := by
  let group := runGroups s g.val
  let current := eightRoundRun group r.val
  have can : canonical s.rip = true := by rw [entry.pc]; exact (entry.code.code 182 (by decide +kernel)).1
  have loop := runGroups_effect s entry.live entry.index can g.val (by omega)
  have first := eightRoundRun_effect group loop.live r.val (by omega)
  have groupPC : group.rip = base + 182#64 := by
    rw [show group.rip = _ from loop.pc, if_pos g.isLt, BitVec.add_zero, entry.pc]
  have pc : current.rip = base + BitVec.ofNat 64 (roundOffset r.val) := by
    rw [show current.rip = _ from eightRoundRun_pc group r.val loop.live (by omega),
      groupPC, roundOffset, BitVec.ofNat_add, BitVec.add_assoc]
  have bytes (p : Val) (j : Nat) :
      p + BitVec.ofNat 64 (8 * g.val) * 8#64 + BitVec.ofNat 64 (8 * r.val) + BitVec.ofNat 64 j =
        p + BitVec.ofNat 64 (8 * (8 * g.val + r.val) + j) := by
    rw [← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_mul, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  have grants : observedDataGrants auth (instructions (groupRound r.val)) current := by
    apply fragmentDataGrants_fromObservations
    · intro op member u
      exact forms_all u _ op member
    · intro event observed a access p byte
      have listed : a ∈ (blockObservation (instructions (groupRound r.val)) current).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, observed, access⟩
      rw [groupRound_access current first.2.1 r] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      obtain ⟨j, fit, eq⟩ := byte
      subst p
      rcases listed with rfl | rfl
      · change j < 8 at fit
        have addr := first.2.2.2.2.1.trans loop.constants
        change canonical (current.regs.get .rcx + current.regs.get .rbp * 8#64 +
          BitVec.ofNat 64 (8 * r.val) + BitVec.ofNat 64 j) = true ∧ auth.readable _
        rw [show current.regs.get .rcx = _ from addr, show current.regs.get .rbp = _ from first.2.2.2.2.2.trans loop.index, bytes]
        exact entry.table _ (by have := g.isLt; have := r.isLt; omega)
      · change j < 8 at fit
        have addr := first.2.2.2.1.trans loop.schedule
        change canonical (current.regs.get .rsp + current.regs.get .rbp * 8#64 +
          BitVec.ofNat 64 (8 * r.val) + BitVec.ofNat 64 j) = true ∧ auth.readable _
        rw [show current.regs.get .rsp = _ from addr, show current.regs.get .rbp = _ from first.2.2.2.2.2.trans loop.index, bytes]
        exact entry.schedule _ (by have := g.isLt; have := r.isLt; omega)
  have complete : ∀ j : Fin 8, checkedFragment decodeChunk blockImage (roundOffset j.val)
      (instructions (groupRound j.val)) = true := by decide +kernel
  exact fragmentPlacement_fromText (off := roundOffset r.val) (complete r) pc txt entry.code grants
    (groupRound_preserves r current first.2.1).1

set_option maxRecDepth 8192 in
private theorem shaRoundGroup_nativeAccess {base auth s} (entry : SHARoundsMemory base auth s)
    (g : Fin 10) (text : loaded blockImage base (runGroups s g.val)) :
    groupPlacement base auth (runGroups s g.val) ∧ loaded blockImage base (runGroups s (g.val + 1)) := by
  let group := runGroups s g.val
  let tail := eightRoundRun group 8
  have can : canonical s.rip = true := by rw [entry.pc]; exact (entry.code.code 182 (by decide +kernel)).1
  have loop := runGroups_effect s entry.live entry.index can g.val (by omega)
  have extend (n : Nat) (fit : n ≤ 8) : loaded blockImage base (eightRoundRun group n) := by
    induction n with
    | zero => exact text
    | succ n ih =>
      have before := ih (by omega)
      have one := shaRound_nativeAccess entry g ⟨n, by omega⟩ before
      exact fragment_keepsText one entry.code before
  have groupPC : group.rip = base + 182#64 := by rw [show group.rip = _ from loop.pc, if_pos g.isLt, BitVec.add_zero, entry.pc]
  have lastPC : tail.rip = base + 1052#64 := by
    rw [show tail.rip = _ from eightRoundRun_latch group loop.live, groupPC, BitVec.add_assoc]
    rfl
  have after := eightRoundRun_effect group loop.live 8 (by decide)
  have index : tail.regs.get .rbp = BitVec.ofNat 64 (8 * g.val) := after.2.2.2.2.2.trans loop.index
  have back : canonical (tail.rip - 870#64) = true := by
    rw [lastPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (entry.code.code 182 (by decide +kernel)).1
  have jump := groupLatch_effect g tail after.2.1 index back
  have last := extend 8 (by decide)
  have latch : MachineSeedAccess decodeChunk blockImage base auth tail groupLatch :=
    fragmentPlacement_fromText (off := 1052) (by decide +kernel) lastPC last entry.code
      ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩ jump.2.2.2
  refine ⟨⟨fun r => compressorFragment (shaRound_nativeAccess entry g r (extend r.val (by omega))),
    compressorFragment latch⟩, ?_⟩
  exact fragment_keepsText latch entry.code last

set_option maxRecDepth 8192 in
theorem seedSHARounds_fromMemory {base auth s} (entry : SHARoundsMemory base auth s) :
    (∀ i < 10, groupPlacement base auth (runGroups s i)) ∧ loaded blockImage base (runGroups s 10) := by
  have text (n : Nat) (fit : n ≤ 10) : loaded blockImage base (runGroups s n) := by
    induction n with
    | zero => exact entry.text
    | succ n ih => exact (shaRoundGroup_nativeAccess entry ⟨n, by omega⟩ (ih (by omega))).2
  exact ⟨fun i fit => (shaRoundGroup_nativeAccess entry ⟨i, fit⟩ (text i (by omega))).1, text 10 (by decide)⟩

end Crypto.Ed25519.PublicKey.X86_64
