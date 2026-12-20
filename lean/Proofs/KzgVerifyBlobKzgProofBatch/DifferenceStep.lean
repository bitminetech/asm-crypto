import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceProgress
import Proofs.KzgVerifyImpl.Negative
import Proofs.KzgVerifyImpl.Calls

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

open Crypto.Kzg.VerifyImpl (ScalarAt Negated field)
open Crypto.BlsG1Double (pointValue readPoint decode coordinates onCurve)
open Weights (delta)
variable {v : Input} {r : Region} {a : Batch} {n i : Nat} {m t : Arm64.Memory}
    {x : Values}

structure Current (v : Input) (r : Region) (m : Arm64.Memory) (a : Batch) (i : Nat) (x : Values)
    : Prop extends Progress v r m a i where
  lt : i < v.blobs.size
  cg : a.2.1[i]? = some x.commitment
  ys : a.2.2.2.1[i]? = some x.y

theorem Progress.current (h : Progress v r m a i) (lt : i < v.blobs.size) :
    ∃ x, Current v r m a i x := by
  obtain ⟨x,eq,_⟩ := h.rows.memory i lt
  exact ⟨x,h,lt,eq.2.1,eq.2.2.2.1⟩

theorem Current.keep (h : Current v r m a i x) (ready : Ready r v.capacity v.blobs.size)
    (frame : Frame r v.blobs.size i m t) : Current v r t a i x :=
  ⟨h.toProgress.keep ready frame,h.lt,h.cg,h.ys⟩

theorem Current.operands (h : Current v r m a i x) :
    HasPoint m (Column.cg.cell r v.blobs.size i) x.commitment ∧
    ScalarAt m (Column.ys.cell r v.blobs.size i).base x.y := by
  obtain ⟨y,eq,vals⟩ := h.rows.memory i h.lt
  have cg := Option.some.inj (h.cg.symm.trans eq.2.1)
  have ys := Option.some.inj (h.ys.symm.trans eq.2.2.2.1)
  rw [cg,ys]
  have encoded : field m (Column.ys.cell r v.blobs.size i).base = encode y.y :=
    congrArg (toLE 32) vals.y
  exact ⟨vals.commitment,by
    constructor
    · rw [encoded]
      change EthLib.Base.ByteOrder.ofLE (encode y.y) < _
      rw [read_encode]
      exact FrInverse.encoded_canonical _
    · rw [encoded,decoded]⟩

theorem Current.negated (h : Current v r m a i x) (ready : Ready r v.capacity v.blobs.size)
    (value : Negated m t (Column.ys.cell r v.blobs.size i).base (neg r).base) :
    Current v r t a i x ∧ ScalarAt t (neg r).base (-x.y) := by
  refine ⟨h.keep ready ?_,h.operands.2.neg value.value⟩
  exact Frame.from_write (x := 524784) (len := 32) ready h.bound
    (by have := ready.space;omega) (.inr (.inl (by decide))) (fun q _ => value.frame q)

theorem Current.canonical (h : Current v r m a i x) (ready : Ready r v.capacity v.blobs.size)
    (input : ScalarAt m (neg r).base (-x.y))
    (value : field t (scalar r).base = FrCanonical.referenceBytes (field m (neg r).base))
    (keep : ∀ q, r.Contains q → ¬(scalar r).Contains q → t.cells q = m.cells q) :
    Current v r t a i x ∧ residue t (scalar r).base = (-x.y).val :=
  ⟨h.keep ready (Frame.from_write (x := 524320) (len := 32) ready h.bound
    (by have := ready.space;omega) (.inl (by decide)) keep),input.canon value⟩

def product (x : Values) := Crypto.BlsG1Mul.reference (-x.y).val G1.generator

theorem Current.multiply (h : Current v r m a i x) (ready : Ready r v.capacity v.blobs.size)
    (input : residue m (scalar r).base = (-x.y).val) (gen : HasPoint m (tmp r) G1.generator)
    (out : pointValue t (multiple r).base =
      coordinates (Crypto.BlsG1Mul.reference (residue m (scalar r).base) (decode (readPoint m (tmp r).base))))
    (keep : ∀ q, r.Contains q → ¬(multiple r).Contains q → t.cells q = m.cells q) :
    Current v r t a i x ∧ HasPoint t (multiple r) (product x) := by
  rw [input,gen.value] at out
  exact ⟨h.keep ready (Frame.from_write (x := 524928) (len := 144) ready h.bound
    (by have := ready.space;omega) (.inr (.inl (by decide))) keep),
    HasPoint.from_value out (BlsG1Mul.reference_on_curve _ _ gen.curve)⟩

theorem Current.add (h : Current v r m a i x) (ready : Ready r v.capacity v.blobs.size)
    (input : HasPoint m (multiple r) (product x))
    (out : pointValue t (dest r v.blobs.size i).base =
      BlsG1Add.reference (readPoint m (Column.cg.cell r v.blobs.size i).base) (readPoint m (multiple r).base))
    (keep : ∀ q, r.Contains q → ¬(dest r v.blobs.size i).Contains q → t.cells q = m.cells q) :
    Progress v r t a (i+1) := by
  rw [BlsG1Add.reference,h.operands.1.value,input.value] at out
  refine h.toProgress.advance ready h.lt (Frame.from_write (x := cm v.blobs.size i) (len := 144)
    ready h.bound (by have := ready.space;have := h.lt;unfold cm;omega) (.inr (.inr le_rfl)) keep) ?_
  simp only [Weights.nativeTerms,Array.getElem_zipWith]
  rw [(Array.getElem?_eq_some_iff.mp h.cg).choose_spec,(Array.getElem?_eq_some_iff.mp h.ys).choose_spec]
  exact HasPoint.from_value out (BlsG1Add.add_on_curve _ _ h.operands.1.curve input.curve)

#print axioms Progress.current
#print axioms Current.keep
#print axioms Current.operands
#print axioms Current.negated
#print axioms Current.canonical
#print axioms Current.multiply
#print axioms Current.add

end Crypto.Kzg.VerifyBlobKzgProofBatch.Differences
