import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchReady

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

variable {c : Context} {s : CPU} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Block.At.initial (h : Block.At c .reset s) :
    (Block.index (reset s)).toNat = 0 ∧ Block.count (reset s) = Block.count s := by
  obtain ⟨_,k,m,_⟩ := h.reset_effect
  constructor
  · rw [Block.index,Block.addr,k.1,m]
    exact congrArg BitVec.toNat (SearchSlots.updated s.mem (s.reg 2) 0)
  · simp only [Block.count,k.1,m]
    exact SearchSlots.preserved _ _ _ 88#64 (by decide)

structure Initial (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : CPU) : Prop where
  start : Block.At c .reset s
  count : (Block.count s).toNat = keys.size
  data : Contents keys key (reset s)
  access : Access keys (reset s)
  indexRead : R s.mem (Block.addr s)
  countRead : R s.mem (s.reg 2 + 88#64)

theorem Initial.cursor (h : Initial c keys key s) :
    Cursor c keys key 0 (reset s) := by
  obtain ⟨pc,k,m,_⟩ := h.start.reset_effect
  have image : Installed c (reset s) := Blocks.keep h.start.path h.start.image
  have n : (Block.count (reset s)).toNat = keys.size := by rw [h.start.initial.2,h.count]
  refine ⟨⟨pc,image,?_⟩,h.start.initial.1,n,Nat.zero_le _⟩
  rw [Block.rights,Block.Rights,Block.addr,k.1,m]
  exact ⟨h.indexRead.after _ _,h.countRead.after _ _⟩

theorem Initial.run (h : Initial c keys key s) : Run c keys key s :=
  ⟨h.start,Ready.walk ⟨h.cursor,h.data,h.access⟩⟩

#print axioms Initial.cursor
#print axioms Initial.run
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
