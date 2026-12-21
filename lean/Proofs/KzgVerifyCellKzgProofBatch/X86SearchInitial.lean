import Proofs.KzgVerifyCellKzgProofBatch.X86SearchReady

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

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Block.At.initial (h : Block.At c .reset s) :
    (Block.index (reset s)).toNat = 0 ∧ Block.count (reset s) = Block.count s := by
  obtain ⟨_,k,m,_⟩ := h.reset_effect
  constructor
  · rw [Block.index,Block.addr,k.1,byteView_read64,m]
    exact congrArg BitVec.toNat (SearchSlots.updated (byteView s.mem) (s.regs.get .rsp) 0)
  · simp only [Block.count,k.1,byteView_read64,m]
    exact SearchSlots.preserved _ _ _ 88#64 (by decide)

structure Initial (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) : Prop where
  start : Block.At c .reset s
  count : (Block.count s).toNat = keys.size
  data : Contents keys key (reset s)
  access : Access c keys (reset s)
  target : canonical (c.base + 518#64) = true

theorem Initial.cursor (h : Initial c keys key s) :
    Cursor c keys key 0 (reset s) := by
  obtain ⟨pc,k,m,_⟩ := h.start.reset_effect
  have image : Installed c (reset s) := h.start.path.keeps_code c.text h.start.image
  have n : (Block.count (reset s)).toNat = keys.size := by rw [h.start.initial.2,h.count]
  have dest : canonical ((reset s).rip + 150#64) = true := by
    rw [pc,BitVec.add_assoc]
    exact h.target
  have live := k.2.2.2.2.2.2.2.trans h.start.live
  exact ⟨⟨pc,image,live,Block.grants .test pc live dest h.access.test⟩,
    h.start.initial.1,n,Nat.zero_le _,dest⟩

theorem Initial.run (h : Initial c keys key s) : Run c keys key s :=
  ⟨h.start,Ready.walk ⟨h.cursor,h.data,h.access⟩⟩

#print axioms Initial.cursor
#print axioms Initial.run
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
