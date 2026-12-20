import Proofs.KzgVerifyBlobKzgProofBatch.WeightInputs
import Proofs.KzgVerifyBlobKzgProofBatch.NativeTerms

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

open Crypto.Kzg.BatchImages.Workspace (blobData blobMsm)
open Crypto.Kzg.G1Fft (HasPoint same_point)

abbrev Inputs (l : Linear) (r : Region) (n : Nat) (m : Arm64.Memory) (a : Batch) :=
  Linear.Stored l r n m (nativeTerms l a).1 (nativeTerms l a).2

def Output (l : Linear) (r : Region) (m : Arm64.Memory) (a : Batch) :=
  HasPoint m (slot r l.result 144) (nativeSum l a)

def Frame (l : Linear) (r : Region) (n : Nat) (m t : Arm64.Memory) :=
  ∀ x len, Usable r x len → x+len ≤ blobMsm n → (x+len ≤ l.result ∨ l.result+144 ≤ x) →
    ∀ q, (slot r x len).Contains q → t.cells q = m.cells q

variable {l : Linear} {r : Region} {m t u : Arm64.Memory} {a : Batch} {v : Input} {n cap : Nat}

theorem Frame.of_result (ready : Ready r cap n)
    (kept : ∀ q, r.Contains q → ¬ (l.request r n).writable q → t.cells q = m.cells q) :
    Frame l r n m t := by
  have space := ready.space
  intro x len ok bound order q hit
  apply kept q (ok.inside _ hit)
  rintro (work|out)
  · have fit : 8 + (blobMsm n+8) + (37160 + 32*n) ≤ r.bytes := by
      unfold blobMsm blobData;omega
    exact ready.separate (a := x) (al := len) (by omega) fit q ⟨hit,work⟩
  · rcases order with before | after
    · have fit : 8 + l.result + 144 ≤ r.bytes := by cases l <;> simp [Linear.result] <;> omega
      exact ready.separate before fit q ⟨hit,out⟩
    · unfold blobMsm blobData at bound
      exact ready.separate after (bl := len) (by omega) q ⟨out,hit⟩

theorem Frame.trans (h : Frame l r n m t) (g : Frame l r n t u) : Frame l r n m u :=
  fun x len ok bound ord q hit => (g x len ok bound ord q hit).trans (h x len ok bound ord q hit)

theorem Frame.columns (h : Frame l r n m t) (ready : Ready r cap n) :
    Preserves r n n m t := by
  intro j lt d
  apply h _ _ (Column.usable ready lt d)
  · cases d <;> simp only [Column.start,Column.width,blobMsm,blobData] <;> omega
  · right
    cases d <;> cases l <;> simp only [Column.start,Column.width,Linear.result] <;> omega

theorem Frame.scalar (h : Frame l r n m t) (ready : Ready r cap n) (p : Bool) (j : Nat) (lt : j < n) :
    residue t (cell r n j p).base = residue m (cell r n j p).base := by
  apply scalar_same (usable ready lt p).valid rfl
  apply h _ _ (usable ready lt p)
  · cases p <;> simp [off,start,blobMsm,blobData] <;> omega
  · right
    cases p <;> cases l <;> simp [off,start,Linear.result] <;> omega

theorem Powers.preserve (h : Powers v r m a) (ready : Ready r v.capacity v.blobs.size)
    (frame : Frame l r v.blobs.size m t) : Powers v r t a :=
  ⟨h.rows.keep ready (frame.columns ready),
    fun j lt => (frame.scalar ready false j lt).trans (h.table j lt)⟩

theorem Products.preserve (h : Products v r m a n) (ready : Ready r v.capacity v.blobs.size)
    (frame : Frame l r v.blobs.size m t) : Products v r t a n :=
  ⟨h.toPowers.preserve ready frame,h.bound,fun j lt =>
    (frame.scalar ready true j (lt.trans_le h.bound)).trans (h.values j lt)⟩

theorem Output.preserve {k : Linear} (h : Output k r m a) (ready : Ready r cap n)
    (frame : Frame l r n m t) (ne : k ≠ l) : Output k r t a := by
  have ok := (Linear.regions k ready).2.2.2.2
  apply HasPoint.move h
  apply same_point ok.valid rfl
  apply frame _ _ ok
  · cases k <;> simp [Linear.result,blobMsm,blobData] <;> omega
  · cases k <;> cases l <;> first | contradiction | decide

theorem proof_terms (aligned : Aligned n a) :
    nativeTerms .proofs a = (a.2.2.2.2.2,powers a n) ∧
    nativeTerms .products a = (a.2.2.2.2.2,products a n) := by
  rw [← aligned.1]
  exact ⟨rfl,rfl⟩

theorem Powers.inputs (h : Powers v r m a) (headers : Header r v.blobs.size m) :
    Inputs .proofs r v.blobs.size m a := by
  rw [Inputs,(proof_terms h.rows.toPrefix.aligned).1]
  exact h.linear headers

theorem Products.inputs (h : Products v r m a v.blobs.size) (headers : Header r v.blobs.size m) :
    Inputs .products r v.blobs.size m a := by
  rw [Inputs,(proof_terms h.rows.toPrefix.aligned).2]
  exact h.linear headers

theorem first_iff (aligned : Aligned n a) : Output .proofs r m a ↔ First r m n a := by
  rw [Output,nativeSum,(proof_terms aligned).1];rfl

theorem same_scalars (one : Inputs l r n m a) (two : Inputs l r n t a) :
    (l.request r n).xs m = (l.request r n).xs t := by
  apply Vector.toArray_inj.mp
  exact one.arrays.2.trans two.arrays.2.symm

#print axioms Frame.of_result
#print axioms Frame.trans
#print axioms Frame.columns
#print axioms Frame.scalar
#print axioms Powers.preserve
#print axioms Products.preserve
#print axioms Output.preserve
#print axioms proof_terms
#print axioms Powers.inputs
#print axioms Products.inputs
#print axioms first_iff
#print axioms same_scalars

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
