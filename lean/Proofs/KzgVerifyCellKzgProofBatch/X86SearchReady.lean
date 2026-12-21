import Proofs.KzgVerifyCellKzgProofBatch.X86SearchPermissions

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Ready.advance (h : Ready c keys key j s) (lt : j < Lookup.position keys key) :
    Ready c keys key (j+1) (advanced s) := by
  have miss := h.miss lt
  have a := h.access_after miss
  obtain ⟨pc,k,_⟩ := miss.effect
  have dest : Block.Target (advanced s) .test := by
    rw [Block.Target,pc,← h.atTest.pc]
    exact h.atTest.target
  have grant := Block.grants .test pc (k.2.2.2.2.2.2.2.trans miss.live) dest a.test
  exact ⟨miss.next grant,h.data.advance miss,a⟩

theorem Ready.insert (h : Ready c keys key j s) (eq : j = keys.size) : Insert c keys key j s := by
  obtain ⟨pc,k,_⟩ := h.atTest.effect
  rw [if_neg (Nat.not_lt.mpr eq.ge)] at pc
  refine ⟨h.atTest,eq,Block.grants .insert pc (k.2.2.2.2.2.2.2.trans h.atTest.live) trivial ?_⟩
  rw [Block.Allowed,Block.accesses,h.atTest.slot,k.1,eq]
  exact h.access.insert

theorem Ready.resolve (h : Ready c keys key (Lookup.position keys key) s) :
    Resolve c keys key s := by
  have pick : Select c keys key s := by
    dsimp only [Select]
    split
    · rename_i eq
      exact ⟨h.insert eq,h.data.outside _ eq.le⟩
    · rename_i ne
      exact h.visit (Nat.lt_of_le_of_ne (Lookup.bound _ _) ne)
  obtain ⟨pc,k,_,_,_,dst⟩ := pick.effect
  refine ⟨pick,Block.grants .publish pc pick.installed.2 trivial ?_⟩
  simp only [Block.Allowed,Block.accesses,Block.addr,k.1,dst]
  exact h.access.publish

theorem Ready.reach (h : Ready c keys key 0 s) (le : j ≤ Lookup.position keys key) :
    Ready c keys key j (seek s j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact (ih (by omega)).advance le

theorem Ready.walk (h : Ready c keys key 0 s) : Walk c keys key s :=
  ⟨fun _ lt => (h.reach lt.le).miss lt,(h.reach (Nat.le_refl _)).resolve⟩

#print axioms Ready.advance
#print axioms Ready.resolve
#print axioms Ready.walk
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
