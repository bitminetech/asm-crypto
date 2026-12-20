import Proofs.KzgVerifyBlobKzgProofBatch.WeightLayout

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

variable {r : Region} {v : Input} {a : Batch} {m t : Arm64.Memory} {n i : Nat} {p : Bool}
    {x y : Fr}

structure Arguments (r : Region) (n i : Nat) (p : Bool) (m : Arm64.Memory) (x y : Fr) : Prop where
  fst : residue m (left r n i p).base = encodeValue x
  snd : residue m (right r n i p).base = encodeValue y

theorem Arguments.keep (h : Arguments r n i p m x y) {cap : Nat} (ready : Ready r cap n)
    (lt : i < n) (pos : p = false → 0 < i)
    (same : ∀ q, r.Contains q → t.cells q = m.cells q) :
    Arguments r n i p t x y := by
  obtain ⟨one,two,_⟩ := operands ready lt pos
  have len : (left r n i p).bytes = 32 ∧ (right r n i p).bytes = 32 := by
    cases p <;> exact ⟨rfl,rfl⟩
  exact ⟨(scalar_same one len.1 (fun q hit => same q (inside ready lt p q (.inl hit)))).trans h.fst,
    (scalar_same two len.2 (fun q hit => same q (inside ready lt p q (.inr (.inl hit))))).trans h.snd⟩

theorem Progress.args (h : Progress v r m a (i+1)) (lt : i+1 < v.blobs.size) :
    Arguments r v.blobs.size (i+1) false m
      (power (randomValue a) v.blobs.size i (by omega)) (randomValue a) :=
  ⟨(h.operands lt).1,(h.operands lt).2⟩

theorem Products.args (h : Products v r m a i) (lt : i < v.blobs.size) :
    Arguments r v.blobs.size i true m
      (a.2.2.1[i]'(lt.trans_eq h.rows.toPrefix.aligned.2.2.1.symm))
      (power (randomValue a) v.blobs.size i lt) :=
  ⟨h.toPowers.operand lt,h.table i lt⟩

#print axioms Arguments.keep
#print axioms Progress.args
#print axioms Products.args

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
