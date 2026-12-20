import Proofs.KzgVerifyBlobKzgProofBatch.Columns

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.Baseline (Region Address)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Kzg (Bytes48 validateKzgG1Point computeChallenge blobToPolynomial
  evaluatePolynomialInEvaluationForm Polynomial Blob)

def Values.atIndex (x : Values) (cb pb : Bytes48) (i : Nat) (a : Batch) : Prop :=
  a.1[i]? = some ⟨cb⟩ ∧ a.2.1[i]? = some x.commitment ∧ a.2.2.1[i]? = some x.z ∧
  a.2.2.2.1[i]? = some x.y ∧ a.2.2.2.2.1[i]? = some ⟨pb⟩ ∧ a.2.2.2.2.2[i]? = some x.proof

def Values.append (x : Values) (a : Batch) (cb pb : Bytes48) :=
  push a cb pb x.commitment x.proof x.z x.y

variable {a : Batch} {i j : Nat} {x y : Values} {c p u w : Bytes48}

theorem Values.last (h : Aligned i a) (x : Values) (c p : Bytes48) :
    x.atIndex c p i (x.append a c p) := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp only [atIndex,append,push,Array.getElem?_push,h₁,h₂,h₃,h₄,h₅,h₆]
  simp

theorem Values.previous (h : Aligned i a) (lt : j < i) (old : x.atIndex c p j a) :
    x.atIndex c p j (y.append a u w) := by
  rcases a with ⟨cs,cg,zs,ys,ps,pg⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simpa [atIndex,append,push,Array.getElem?_push,h₁,h₂,h₃,h₄,h₅,h₆,lt.ne] using old

structure Values.Correct (x : Values) (b : Blob) (c p : Bytes48) : Prop where
  commitment : validateKzgG1Point c = .ok x.commitment
  polynomial : ∃ poly : Polynomial, blobToPolynomial b = .ok poly ∧
    evaluatePolynomialInEvaluationForm poly x.z = .ok x.y
  point : computeChallenge b ⟨c⟩ = x.z
  proof : validateKzgG1Point p = .ok x.proof

theorem Values.Correct.collect {b : Blob} (ok : x.Correct b c p) :
    collect a ((b,c,p),i) = .ok (x.append a c p) := by
  obtain ⟨_,poly,answer⟩ := ok.polynomial
  exact accepted ok.commitment poly ok.point answer ok.proof

structure Rows (v : Input) (r : Region) (m : Arm64.Memory) (i : Nat) (a : Batch) : Prop extends Prefix v i a where
  memory : ∀ j (lt : j < i), ∃ x : Values,
    x.atIndex (v.commitments[j]'(by omega)) (v.proofs[j]'(by omega)) j a ∧
      Stored r v.blobs.size j m x

variable {v : Input} {r : Region} {m t : Arm64.Memory}

theorem Rows.start (room : BatchResult.required v.blobs.size ≤ v.capacity)
    (cs : v.commitments.size = v.blobs.size) (ps : v.proofs.size = v.blobs.size) :
    Rows v r m 0 empty :=
  ⟨Prefix.start room cs ps,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩

def Preserves (r : Region) (n i : Nat) (m t : Arm64.Memory) :=
  ∀ j, j < i → ∀ (d : Column) (p : Address), (d.cell r n j).Contains p → t.cells p = m.cells p

theorem Rows.keep (h : Rows v r m i a) (ready : Ready r v.capacity v.blobs.size)
    (same : Preserves r v.blobs.size i m t) : Rows v r t i a := by
  refine ⟨h.toPrefix,?_⟩
  intro j lt
  obtain ⟨x,row,stored⟩ := h.memory j lt
  exact ⟨x,row,stored.keep ready (lt.trans_le h.bound) (same j lt)⟩

theorem Rows.step (h : Rows v r m i a) (lt : i < v.blobs.size)
    (ok : x.Correct v.blobs[i] (v.commitments[i]'(by have := h.commitments;omega))
      (v.proofs[i]'(by have := h.proofs;omega)))
    (stored : Stored r v.blobs.size i m x) :
    Rows v r m (i+1) (x.append a (v.commitments[i]'(by have := h.commitments;omega))
      (v.proofs[i]'(by have := h.proofs;omega))) := by
  refine ⟨h.toPrefix.step lt ok.collect,?_⟩
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with prev|rfl
  · obtain ⟨y,row,old⟩ := h.memory j prev
    exact ⟨y,Values.previous h.aligned prev row,old⟩
  · exact ⟨x,Values.last h.aligned _ _ _,stored⟩

#print axioms Values.last
#print axioms Values.previous
#print axioms Values.Correct.collect
#print axioms Rows.start
#print axioms Rows.keep
#print axioms Rows.step
end Crypto.Kzg.VerifyBlobKzgProofBatch
