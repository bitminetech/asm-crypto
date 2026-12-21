import Proofs.KzgVerifyCellKzgProofBatch.SearchSeparation
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchInsert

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

open Crypto.X86_64 (byteView_read64 byteView_write64)

open Block (destination index)
open SearchSlots (Separate)

def published (s : Cpu) := out .publish s

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Insert.indices (h : Insert c keys key j s) (sep : Separate (s.regs.get .rsp) (entry s j)) :
    index (inserted s) = BitVec.ofNat 64 j ∧ destination (inserted s) = destination s := by
  obtain ⟨_,keep,m,_⟩ := h.effect
  have val : index s = BitVec.ofNat 64 j := by rw [← h.current]; simp
  have atSlot (a : BitVec 64) (choice : a = 8#64 ∨ a = 96#64 ∨ a = 104#64) :
      (byteView (inserted s).mem).read64 (s.regs.get .rsp+a) = (byteView s.mem).read64 (s.regs.get .rsp+a) := by
    rw [m,insertion]
    exact sep.afterInsert _ _ _ _ choice
  constructor
  · rw [← val]
    simp only [index,Block.addr,keep.1,byteView_read64]
    exact atSlot 96#64 (by decide)
  · simp only [destination,row,keep.1,byteView_read64,atSlot 8#64 (by decide),atSlot 104#64 (by decide)]

theorem Visit.indices (h : Visit c keys key j s) :
    index (visited s) = BitVec.ofNat 64 j ∧ destination (visited s) = destination s := by
  obtain ⟨_,keep,m,_,r⟩ := h.effect
  have val : index s = BitVec.ofNat 64 j := by rw [← h.current]; simp
  rw [← val]
  simp only [index,Block.addr,destination,r,keep.1,m,and_self]

theorem Block.At.publish {s : Cpu} (h : Block.At c .publish s) :
    let u := published s
    u.rip = c.base + 554#64 ∧ Arrays.Keep s u ∧
    (byteView u.mem) = (byteView s.mem).write64 (destination s) (index s) ∧
    second u = second s := by
  obtain ⟨pc,keep,mem,rest⟩ := Block.publish_effect s h.live
  refine ⟨?_,keep,?_,rest⟩
  · rw [published,pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [published,mem,byteView_write64]

theorem Block.At.paired_publish (h : Block.At c .publish s) (g : Block.At c .publish t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (same : destination s = destination t) :
    ∃ log, Path c s log (published s) ∧ Path c t log (published t) ∧ log.length = 4 :=
  h.paired g stack same

#print axioms Insert.indices
#print axioms Visit.indices
#print axioms Block.At.publish
#print axioms Block.At.paired_publish
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
