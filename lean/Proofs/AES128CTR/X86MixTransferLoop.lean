import Proofs.AES128CTR.X86MixTransfer
import Proofs.AES128CTR.X86MixPlanes

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ARM64.Imported (region_store_delta)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (read64_write64)

def transferWord (addKey : Bool) (data source : Val) : Val := if addKey then data ^^^ source else source

def TransferSeparation (s : Cpu) (addKey : Bool) : Prop :=
  ∀ i j k : Fin 8, 8 ≤ (laneAddress (s.regs.get (transferSourceRegister addKey)) i + BitVec.ofNat 64 k.val -
    laneAddress (s.regs.get .rdi) j).toNat

private theorem transfer_source_not_modified (addKey : Bool) :
    transferSourceRegister addKey ≠ .rax ∧ transferSourceRegister addKey ≠ .rcx := by
  cases addKey <;> decide

private theorem transfer_writes (s out : Cpu) (addKey : Bool) (i : Fin 8)
    (count : s.regs.get .rcx = BitVec.ofNat 64 i.val) (mem : out.mem = transferMemory s addKey)
    (dest : out.regs.get .rdi = s.regs.get .rdi)
    (src : out.regs.get (transferSourceRegister addKey) = s.regs.get (transferSourceRegister addKey))
    (apart : TransferSeparation s addKey) :
    readMixPlanes out (transferSourceRegister addKey) = readMixPlanes s (transferSourceRegister addKey) ∧
    (∀ j, readMixPlanes out .rdi j = if j = i then
      transferWord addKey (readMixPlanes s .rdi j) (readMixPlanes s (transferSourceRegister addKey) j)
      else readMixPlanes s .rdi j) := by
  have written : out.mem = s.mem.writeSize .q (laneAddress (s.regs.get .rdi) i)
      (transferWord addKey (readMixPlanes s .rdi i) (readMixPlanes s (transferSourceRegister addKey) i)) := by
    rw [mem]
    unfold transferMemory
    rw [indexed_lane_address s .rdi i count, indexed_lane_address s _ i count]
    rfl
  refine ⟨?_, ?_⟩
  · funext j
    unfold readMixPlanes
    rw [src, written]
    exact read_word_outside_store _ _ _ _ (apart j i)
  · intro j
    unfold readMixPlanes
    rw [dest, written]
    by_cases same : j = i
    · subst j
      rw [if_pos rfl, read64_write64]
      rfl
    · rw [if_neg same, read_other_plane _ _ _ _ _ same]

def runTransfers (s : Cpu) (addKey : Bool) : Nat → Cpu
  | 0 => s
  | n + 1 => transferStep addKey (runTransfers s addKey n)

structure TransferProgress (base : Val) (s out : Cpu) (addKey : Bool) (n : Nat) : Prop where
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none
  count : out.regs.get .rcx = BitVec.ofNat 64 n
  pc : out.rip = mixPC base (if n < 8 then transferPC addKey else transferEnd addKey)
  source : readMixPlanes out (transferSourceRegister addKey) = readMixPlanes s (transferSourceRegister addKey)
  data : ∀ i : Fin 8, readMixPlanes out .rdi i =
    if i.val < n then transferWord addKey (readMixPlanes s .rdi i)
      (readMixPlanes s (transferSourceRegister addKey) i) else readMixPlanes s .rdi i
  frame : ∀ p, 64 ≤ (p - s.regs.get .rdi).toNat → out.mem.read p = s.mem.read p

attribute [local irreducible] transferStep

theorem transfer_progress (base : Val) (s : Cpu) (addKey : Bool) (n : Nat) (bound : n ≤ 8)
    (live : s.ms = none) (count : s.regs.get .rcx = 0#64) (pc : s.rip = mixPC base (transferPC addKey))
    (loop : canonical (mixPC base (transferPC addKey)) = true) (apart : TransferSeparation s addKey) :
    TransferProgress base s (runTransfers s addKey n) addKey n := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => rfl, live, count, pc, rfl, fun _ => by simp [runTransfers], fun _ _ => rfl⟩
  | succ n ih =>
    let before := runTransfers s addKey n
    let i : Fin 8 := ⟨n, by omega⟩
    have prior := ih (by omega)
    have cursor : before.rip = mixPC base (transferPC addKey) := by
      simpa only [if_pos (show n < 8 by omega)] using prior.pc
    have keepSource := transfer_source_not_modified addKey
    have disjoint : TransferSeparation before addKey := by
      unfold TransferSeparation
      rw [prior.regs _ keepSource.1 keepSource.2, prior.regs .rdi (by decide) (by decide)]
      exact apart
    obtain ⟨mem, active, next, regs, endPC⟩ := transfer_step_effect before base addKey i prior.live cursor prior.count loop
    obtain ⟨source, data⟩ := transfer_writes before (transferStep addKey before) addKey i prior.count mem
      (regs .rdi (by decide) (by decide)) (regs _ keepSource.1 keepSource.2) disjoint
    refine ⟨fun r a c => (regs r a c).trans (prior.regs r a c), active, next, endPC, source.trans prior.source, ?_, ?_⟩
    · intro j
      change readMixPlanes (transferStep addKey before) .rdi j = _
      rw [data, prior.source, prior.data j]
      by_cases current : j = i
      · subst j
        rw [if_pos rfl, if_neg (Nat.lt_irrefl n), if_pos (show i.val < n + 1 by exact Nat.lt_succ_self n)]
      · have other : j.val ≠ n := fun eq => current (Fin.ext eq)
        rw [if_neg current]
        by_cases priorLane : j.val < n
        · rw [if_pos priorLane, if_pos (show j.val < n + 1 by omega)]
        · rw [if_neg priorLane, if_neg (show ¬j.val < n + 1 by omega)]
    · intro p outside
      change (transferStep addKey before).mem.read p = _
      have slot : 8 ≤ (p - mixIndexedAddress before .rdi).toNat := by
        rw [indexed_lane_address before .rdi i prior.count, laneAddress, prior.regs .rdi (by decide) (by decide)]
        exact region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
      rw [mem]
      unfold transferMemory
      exact (store64_outside _ _ _ _ slot).trans (prior.frame p outside)

end Crypto.AES128CTR.X86_64
