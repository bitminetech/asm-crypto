import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open Crypto.Kzg.G1Fft (HasPoint pointSlot)

structure Header (r : Region) (n : Nat) (m : Arm64.Memory) : Prop where
  count : m.read64 (Linear.proofs.request r n).count = BitVec.ofNat 64 n
  size : m.read64 (Linear.proofs.request r n).work = BitVec.ofNat 64 (37160 + 32*n)

variable {v : Input} {r : Region} {m t : Arm64.Memory} {a : Batch} {i : Nat}

theorem Powers.point (h : Powers v r m a) (l : Linear) (pg : l ≠ .differences)
    (i : Nat) (lt : i < v.blobs.size) :
    HasPoint m (pointSlot (l.request r v.blobs.size).data i)
      (a.2.2.2.2.2[i]'(lt.trans_eq h.rows.toPrefix.aligned.2.2.2.2.2.symm)) := by
  obtain ⟨x,stored,mem⟩ := h.rows.memory i lt
  rw [Column.proof_slot _ _ _ _ pg,(Array.getElem?_eq_some_iff.mp stored.2.2.2.2.2).choose_spec]
  exact mem.proof

theorem Powers.linear (h : Powers v r m a) (headers : Header r v.blobs.size m) :
    Linear.Stored .proofs r v.blobs.size m a.2.2.2.2.2 (powers a v.blobs.size) := by
  refine ⟨headers.count,headers.size,h.rows.toPrefix.aligned.2.2.2.2.2,
    size_computePowers _ _,h.point .proofs (by decide),?_⟩
  intro j lt
  exact (scalar .proofs r _ j m).trans (h.table j lt)

theorem Products.linear (h : Products v r m a v.blobs.size) (headers : Header r v.blobs.size m) :
    Linear.Stored .products r v.blobs.size m a.2.2.2.2.2 (products a v.blobs.size) := by
  refine ⟨headers.count,headers.size,h.rows.toPrefix.aligned.2.2.2.2.2,
    products_size h.rows.toPrefix.aligned,h.point .products (by decide),?_⟩
  intro j lt
  exact (scalar .products r _ j m).trans (h.values j lt)

#print axioms Powers.point
#print axioms Powers.linear
#print axioms Products.linear

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
