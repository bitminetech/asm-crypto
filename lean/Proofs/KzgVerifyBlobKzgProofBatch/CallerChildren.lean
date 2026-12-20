import Proofs.KzgVerifyBlobKzgProofBatch.CallerFrame

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid disjoint_subsets)

variable {k : Stack} {l : Layout} {v : Input} {r : Region} {d : Nat}

theorem Space.scratchChild (h : Space l v k) (fits : d ≤ k.depth) :
    (stackRegion k.child d).Disjoint (l.scratch v) :=
  fun q hit => h.scratch q ⟨Stack.child_in h.room fits q hit.1,hit.2⟩

theorem Space.childInput (h : Space l v k) (fits : d ≤ k.depth) (src : Source)
    (inside : Within r (l.source src)) : (stackRegion k.child d).Disjoint r :=
  disjoint_subsets (h.inputs src) (Stack.child_in h.room fits) inside

theorem Space.link (h : Space l v k) : k.returnSlot.Valid := by
  rw [← k.slice_link]
  exact regionSlice_valid _ _ _ (Stack.valid h.room) (by
    change k.depth + k.link ≤ k.own + k.link + k.depth
    omega)

theorem Space.linkScratch (h : Space l v k) : k.returnSlot.Disjoint (l.scratch v) :=
  fun q hit => h.scratch q ⟨Stack.link_in h.room q hit.1,hit.2⟩

theorem Space.linkInput (h : Space l v k) (src : Source) (inside : Within r (l.source src)) :
    k.returnSlot.Disjoint r :=
  disjoint_subsets (h.inputs src) (Stack.link_in h.room) inside

theorem Space.hash (h : Space l v k) (ok : (l.buffers v).Valid v)
    {i : Nat} (lt : i < v.blobs.size) (fits : d ≤ k.depth) :
    Hash.Ready ((l.buffers v).layout v i) k.child d :=
  ⟨ok.blob lt,h.valid.blobs.alignment,ok.point lt false,Nat.le_trans fits (Stack.available h.room),
    h.childInput fits .blobs h.valid.blobs.inside,
    h.childInput fits .commitments h.valid.commitments.inside,h.scratchChild fits⟩

#print axioms Space.scratchChild
#print axioms Space.childInput
#print axioms Space.link
#print axioms Space.linkScratch
#print axioms Space.linkInput
#print axioms Space.hash
end Crypto.Kzg.VerifyBlobKzgProofBatch.Caller
