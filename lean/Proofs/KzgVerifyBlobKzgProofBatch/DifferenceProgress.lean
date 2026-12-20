import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceLayout

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Differences

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open EthLib.Cryptography.Bls (G1)
open Crypto.Kzg.G1Fft (HasPoint pointSlot same_point)
open Crypto.Kzg.BatchImages.Workspace (blobMsm blobData)
open Weights (Weighted Output Inputs Powers Header)

structure Progress (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) (i : Nat) : Prop
    extends Weighted v r m a where
  bound : i ≤ v.blobs.size
  written : ∀ j (lt : j < i), HasPoint m (dest r v.blobs.size j)
    ((Weights.nativeTerms .differences a).1[j]'(lt.trans_le (bound.trans_eq (Weights.native_size .differences rows.aligned).1.symm)))

variable {v : Input} {r : Region} {a : Batch} {n i cap : Nat} {m t : Arm64.Memory}

theorem Progress.start (h : Weighted v r m a) : Progress v r m a 0 :=
  ⟨h,Nat.zero_le _,fun j lt => (Nat.not_lt_zero j lt).elim⟩

theorem Frame.sums {l : Linear} (h : Frame r n i m t) (ready : Ready r cap n)
    (early : l ≠ .differences) (out : Output l r m a) : Output l r t a := by
  have ok := (l.regions ready).2.2.2.2
  apply HasPoint.move out
  apply same_point ok.valid rfl
  apply h _ _ ok
  cases l <;> first | contradiction | exact Or.inl (by decide)

theorem Progress.keep (h : Progress v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (frame : Frame r v.blobs.size i m t) : Progress v r t a i := by
  have rows := h.rows.keep (t := t) ready (by
    intro j lt d
    apply frame _ _ (Column.usable ready lt d)
    right
    cases d <;> simp only [Column.start,Column.width,cm] <;> omega)
  refine ⟨⟨⟨rows,?_⟩,frame.sums ready (by decide) h.proofs,
    frame.sums ready (by decide) h.products⟩,h.bound,?_⟩
  · intro j lt
    have ok := Weights.usable ready lt false
    refine (scalar_same ok.valid rfl ?_).trans (h.table j lt)
    apply frame _ _ ok
    right
    simp [Weights.off,Weights.start,cm]
    omega
  · intro j lt
    have ok := destination ready (lt.trans_le h.bound)
    apply (h.written j lt).move
    apply same_point ok.valid rfl
    apply frame _ _ ok
    right
    unfold cm
    omega

theorem Progress.advance (h : Progress v r m a i) (ready : Ready r v.capacity v.blobs.size)
    (lt : i < v.blobs.size) (frame : Frame r v.blobs.size i m t)
    (value : HasPoint t (dest r v.blobs.size i)
      ((Weights.nativeTerms .differences a).1[i]'(lt.trans_eq (Weights.native_size .differences h.rows.aligned).1.symm))) :
    Progress v r t a (i+1) := by
  have kept := h.keep ready frame
  refine ⟨kept.toWeighted,lt,?_⟩
  intro j hj
  by_cases eq : j = i
  · subst j;exact value
  · exact kept.written j (by omega)

theorem Progress.inputs (h : Progress v r m a v.blobs.size) (headers : Header r v.blobs.size m) :
    Inputs .differences r v.blobs.size m a := by
  obtain ⟨plen,xlen⟩ := Weights.native_size .differences h.rows.aligned
  refine ⟨headers.count,headers.size,plen,xlen,?_,?_⟩
  · intro j lt
    rw [points]
    exact h.written j lt
  · intro j lt
    have eq : (Weights.nativeTerms .differences a).2 = Weights.powers a v.blobs.size := by
      rw [← h.rows.toPrefix.aligned.1]
      rfl
    have same {x y : Array Fr} (e : x = y) (hx : j < x.size) (hy : j < y.size) :
        x[j] = y[j] := by subst y;rfl
    rw [same eq _ (by simpa [Weights.powers] using lt)]
    exact (Weights.scalar .differences r _ j m).trans (h.table j lt)

#print axioms Progress.start
#print axioms Frame.sums
#print axioms Progress.keep
#print axioms Progress.advance
#print axioms Progress.inputs

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
