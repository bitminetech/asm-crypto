import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchReady

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

variable {c : Context} {s : State} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Block.At.initial (h : Block.At c .reset s) :
    (Block.index (reset s)).toNat = 0 ∧ Block.count (reset s) = Block.count s := by
  obtain ⟨_,k,m,_⟩ := h.reset_effect
  constructor
  · rw [Block.index,Block.addr,k.1,m]
    exact congrArg BitVec.toNat (SearchSlots.updated s.mem (s.sp) 0)
  · simp only [Block.count,k.1,m]
    exact SearchSlots.preserved _ _ _ 88#64 (by decide)

structure Initial (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : State) : Prop where
  start : Block.At c .reset s
  count : (Block.count s).toNat = keys.size
  data : Contents keys key (reset s)
  access : Access keys (reset s)
  indexRead : s.mem.canRead (Block.addr s) 8 = true
  countRead : s.mem.canRead (s.sp + 88#64) 8 = true

theorem Initial.cursor (h : Initial c keys key s) :
    Cursor c keys key 0 (reset s) := by
  obtain ⟨pc,k,m,_⟩ := h.start.reset_effect
  have image : Installed c (reset s) := Blocks.keep h.start.path h.start.image
  have n : (Block.count (reset s)).toNat = keys.size := by rw [h.start.initial.2,h.count]
  refine ⟨⟨pc,image,k.2.2.2.2.2.2.2.2.2.trans h.start.live,?_,?_⟩,h.start.initial.1,n,Nat.zero_le _⟩
  · simpa only [State.spAligned,k.1] using h.start.aligned
  · rw [Block.Permitted,Block.addr,k.1,m]
    exact ⟨canRead_write64 _ _ _ _ _ h.indexRead,canRead_write64 _ _ _ _ _ h.countRead⟩

theorem Initial.run (h : Initial c keys key s) : Run c keys key s :=
  ⟨h.start,Ready.walk ⟨h.cursor,h.data,h.access⟩⟩

#print axioms Initial.cursor
#print axioms Initial.run
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
