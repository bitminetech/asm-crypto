import Proofs.KzgVerifyCellKzgProofBatch.X86SearchMiss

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

open Crypto.X86_64 (byteView_read64)

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Miss.counters (h : Miss c keys key j s) :
    (Block.index (advanced s)).toNat = j+1 ∧ Block.count (advanced s) = Block.count s := by
  obtain ⟨_,keep,mem,_⟩ := h.effect
  have bound : keys.size < 2^64 := h.count ▸ (Block.count s).isLt
  have inside : j+1 < 2^64 := lt_of_le_of_lt h.lt bound
  constructor
  · rw [Block.index,Block.addr,keep.1,byteView_read64,mem]
    exact (congrArg BitVec.toNat (SearchSlots.updated _ (s.regs.get .rsp) (j+1))).trans
      (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt inside])
  · simp only [Block.count,keep.1,byteView_read64,mem]
    exact SearchSlots.preserved _ _ _ 88#64 (by decide)

theorem Miss.next (h : Miss c keys key j s)
    (granted : Block.Grants c .test (advanced s)) :
    Cursor c keys key (j+1) (advanced s) := by
  obtain ⟨pc,k,mem,_⟩ := h.effect
  have image : Installed c (advanced s) :=
    h.start.path.keeps_code c.text h.start.image
  have le : j+1 ≤ Lookup.position keys key := Nat.lt_of_le_of_ne h.le h.ne
  have n := h.counters.2
  have size : (Block.count (advanced s)).toNat = keys.size := by rw [n,h.count]
  refine ⟨⟨pc,image,k.2.2.2.2.2.2.2.trans h.live,granted⟩,h.counters.1,size,le,?_⟩
  rw [pc,← h.pc]
  exact h.target

theorem Miss.addresses (h : Miss c keys key j s) (i : Nat) :
    entry (advanced s) i = entry s i ∧
    Block.destination (advanced s) = Block.destination s := by
  obtain ⟨_,keep,mem,_,r⟩ := h.effect
  constructor
  · simp only [entry,keep.1,byteView_read64,mem]
    have z := SearchSlots.preserved (byteView s.mem) (s.regs.get .rsp) (j+1) 0#64 (by decide)
    rw [BitVec.add_zero] at z
    rw [z]
  · simp only [Block.destination,r,keep.1,byteView_read64,mem]
    rw [SearchSlots.preserved _ _ _ 8#64 (by decide)]

#print axioms Miss.counters
#print axioms Miss.next
#print axioms Miss.addresses
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
