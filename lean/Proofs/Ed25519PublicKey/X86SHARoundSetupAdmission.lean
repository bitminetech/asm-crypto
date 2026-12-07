import Proofs.Ed25519PublicKey.X86SHAScheduleAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (DataAccess)

private theorem observationAppend (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, blockObservation, ih, run, List.foldl_cons]

private theorem computeHashReads (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n ≤ 8) :
    (blockObservation ((List.range n).map loadHashWord) s).flatMap (fun e => e.2.2) =
      (List.range n).map (fun i => (⟨false, s.regs.get .rdi + wordOffset i, 8⟩ : DataAccess)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, observationAppend, List.flatMap_append,
      List.map_append, List.map_singleton, ih (by omega)]
    let ready := hashPrefix s n
    have ptr : ready.regs.get .rdi = s.regs.get .rdi := (prefix_load s live n (by omega)).2.2.1
    have access : (blockObservation [loadHashWord n] ready).flatMap (fun e => e.2.2) =
        [(⟨false, ready.regs.get .rdi + wordOffset n, 8⟩ : DataAccess)] := by
      simp [blockObservation, loadHashWord, Crypto.BlsFpNeg.X86_64.localAccesses,
        Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, wordOffset, Ea.addr, Ea.offset]
    rw [show run ((List.range n).map loadHashWord) s = ready from rfl, access, ptr]

private theorem roundSetup_data (s : Cpu) (live : s.ms = none) :
    (blockObservation roundSetup s).flatMap (fun e => e.2.2) =
      (List.range 8).map (fun i => (⟨false, s.regs.get .rdi + wordOffset i, 8⟩ : DataAccess)) := by
  rw [roundSetup, observationAppend, List.flatMap_append, computeHashReads s live 8 (by decide)]
  change _ ++ [] = _
  rw [List.append_nil]

structure SHARoundSetupMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base + 142#64
  text : loaded blockImage base s
  code : CodeAuthority blockImage base auth
  live : s.ms = none
  read : ∀ j < 64, canonical (s.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedSHARoundSetup_fromMemory {base auth s} (entry : SHARoundSetupMemory base auth s) :
    FragmentPlacement base auth s roundSetup ∧ loaded blockImage base (run roundSetup s) := by
  have grant : observedDataGrants auth roundSetup s := by
    apply fragmentDataGrants_fromObservations
    · intro op m u
      rw [roundSetup, List.mem_append] at m
      rcases m with read | args
      · obtain ⟨i, fit, rfl⟩ := List.mem_map.mp read
        unfold loadHashWord
        split <;> rfl
      · simp only [roundSetupTail, List.mem_cons, List.not_mem_nil, or_false] at args
        rcases args with rfl | rfl <;> rfl
    · intro event observed a access p byte
      have occurred : a ∈ (blockObservation roundSetup s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, observed, access⟩
      rw [roundSetup_data s entry.live, List.mem_map] at occurred
      obtain ⟨i, fit, rfl⟩ := occurred
      obtain ⟨j, small, eq⟩ := byte
      have n := List.mem_range.mp fit
      subst p
      change j < 8 at small
      change canonical (s.regs.get .rdi + wordOffset i + BitVec.ofNat 64 j) = true ∧ auth.readable _
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.read _ (by omega)
  have access : MachineSeedAccess decodeChunk blockImage base auth s roundSetup :=
    fragmentPlacement_fromText (off := 142) (by decide +kernel) entry.pc entry.text entry.code grant
      (roundSetup_effect s entry.live).awake
  exact ⟨compressorFragment access, fragment_keepsText access entry.code entry.text⟩

end Crypto.Ed25519.PublicKey.X86_64
