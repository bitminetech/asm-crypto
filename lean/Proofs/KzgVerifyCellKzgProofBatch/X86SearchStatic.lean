import Proofs.KzgVerifyCellKzgProofBatch.X86CommitmentRoute

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 3900000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
open Blocks (Context)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsMillerLoop (Stack)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Table (Prefix cell source)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Block (ops offset)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix}
  {key : KZGCommitment} {s : Cpu}

structure Permissions (c : Context) (l : Layout) (v : Input) (k : Stack) : Prop where
  back : canonical (c.base + 368#64) = true
  found : canonical (c.base + 535#64) = true
  test : Permitted c.auth (record (c.base + BitVec.ofNat 64 (offset .test))
    (ops .test) [[rd (k.body+96)],[rd (k.body+88)],[]])
  advance : Permitted c.auth (record (c.base + BitVec.ofNat 64 (offset .advance))
    (ops .advance) [[rd (k.body+96),⟨true,k.body+96,8⟩],[]])
  fetch : ∀ i < v.commitments.size, CanFetch c k.body (cell l v 0 i).base
  compare : ∀ i < v.commitments.size, ∀ j < v.commitments.size,
    CompareAllowed c (source l v i).base (source l v j).base
  insert : ∀ i < v.commitments.size, CanInsert c k.body (cell l v 0 i).base
  publish : ∀ i < v.commitments.size, Permitted c.auth (record
    (c.base + BitVec.ofNat 64 (offset .publish)) (ops .publish)
    [[rd (k.body+96)],[rd (k.body+104)],[rd (k.body+8)],[⟨true,(cell l v 1 i).base,8⟩]])

theorem Snapshot.permissions (h : Snapshot l v k p key s) (a : Permissions c l v k) :
    Access c p.keys s := by
  have lt := lt_of_le_of_lt p.sizes.1 h.lt
  refine ⟨a.back,a.found,?_,?_,?_,?_,?_,?_⟩
  · rw [Block.Allowed,Block.accesses,Block.addr,h.stack]
    exact a.test
  · rw [Block.Allowed,Block.accesses,Block.addr,h.stack]
    exact a.advance
  · intro i hi
    rw [h.stack,h.entry_eq]
    exact a.fetch i (hi.trans lt)
  · intro i hi
    rw [h.pointer_eq i hi,h.current]
    exact a.compare _ ((h.stored.valid.source i hi).1.trans h.lt) _ h.lt
  · rw [h.stack,h.entry_eq]
    exact a.insert _ lt
  · rw [Block.Allowed,Block.accesses,Block.addr,h.stack,h.destination_eq]
    exact a.publish _ h.lt
#print axioms Snapshot.permissions
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
