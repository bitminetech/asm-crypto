import Proofs.KzgVerifyCellKzgProofBatch.SearchSeparation
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchInsert

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Block (destination index)
open SearchSlots (Separate)

def published (s : State) := out .publish s

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Insert.indices (h : Insert c keys key j s) (sep : Separate (s.sp) (entry s j)) :
    index (inserted s) = BitVec.ofNat 64 j ∧ destination (inserted s) = destination s := by
  obtain ⟨_,keep,m,_⟩ := h.effect
  have val : index s = BitVec.ofNat 64 j := by rw [← h.current]; simp
  have atSlot (a : BitVec 64) (choice : a = 8#64 ∨ a = 96#64 ∨ a = 104#64) :
      (inserted s).mem.read64 (s.sp+a) = s.mem.read64 (s.sp+a) := by
    rw [m,insertion]
    exact sep.afterInsert _ _ _ _ choice
  constructor
  · rw [← val]
    simp only [index,Block.addr,keep.1,atSlot 96#64 (by decide)]
  · simp only [destination,keep.1,h.effect.2.2.2.2,atSlot 8#64 (by decide)]

theorem Visit.indices (h : Visit c keys key j s) :
    index (visited s) = BitVec.ofNat 64 j ∧ destination (visited s) = destination s := by
  obtain ⟨_,keep,m,_,r⟩ := h.effect
  have val : index s = BitVec.ofNat 64 j := by rw [← h.current]; simp
  rw [← val]
  simp only [index,Block.addr,destination,r,keep.1,m,and_self]

theorem Block.At.publish {s : State} (h : Block.At c .publish s) :
    let u := published s
    u.pc = c.base + 500#64 ∧ Arrays.Keep s u ∧
    u.mem = s.mem.write64 (destination s) (index s) ∧
    second u = second s ∧ row u = row s := by
  obtain ⟨pc,keep,mem,rest⟩ := Block.publish_effect s h.aligned h.rights.1 h.rights.2.1 h.rights.2.2
  refine ⟨?_,keep,mem,rest⟩
  · rw [published,pc,h.pc,BitVec.add_assoc]
    rfl

theorem Block.At.paired_publish (h : Block.At c .publish s) (g : Block.At c .publish t)
    (stack : s.sp = t.sp) (same : destination s = destination t) :
    ∃ log, Path c s log (published s) ∧ Path c t log (published t) ∧ log.length = 3 :=
  h.paired g stack same (h.publish.1.trans g.publish.1.symm)

#print axioms Insert.indices
#print axioms Visit.indices
#print axioms Block.At.publish
#print axioms Block.At.paired_publish
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
