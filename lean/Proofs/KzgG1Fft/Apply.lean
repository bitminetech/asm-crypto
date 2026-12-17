import Proofs.KzgG1Fft.Site

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack residue)
open Crypto.Kzg.FrInverse (decode_encodeValue encoded_canonical)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue onCurve)
open EthLib.Base.ByteOrder (toLE)

variable {r : Request} {f : Stack} {c : Cursor} {m t : Arm64.Memory} {v : Sample}

def ChildResult (r : Request) (f : Stack) (c : Cursor) (m t : Arm64.Memory) (op : Site) : Prop :=
  let a := (op.first r f c).base
  let b := (op.second r f c).base
  let d := (op.dest r f c).base
  match op with
  | .canonical => toLE 32 (residue t d) = Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue m a))
  | .mul => pointValue t d = coordinates (Crypto.BlsG1Mul.reference (residue m b) (decode (readPoint m a)))
  | .neg => Crypto.BlsG1Neg.Result (readPoint m a) (readPoint t d)
  | .diff | .sum => pointValue t d = Crypto.BlsG1Add.reference (readPoint m a) (readPoint m b)

def PointInput (m : Arm64.Memory) (a : Region) :=
  Crypto.BlsG1Neg.Valid (readPoint m a.base) ∧ onCurve (decode (readPoint m a.base))

theorem HasPoint.input {a : Region} {x : Point} (h : HasPoint m a x) : PointInput m a :=
  ⟨h.canonical,by rw [h.value];exact h.curve⟩

def ChildInputs (r : Request) (f : Stack) (c : Cursor) (m : Arm64.Memory) (op : Site) : Prop :=
  let a := op.first r f c
  let b := op.second r f c
  match op with
  | .canonical => residue m a.base < Crypto.Kzg.FrSub.modulus
  | .mul | .neg => PointInput m a
  | .diff | .sum => PointInput m a ∧ PointInput m b

theorem Inputs.required {op : Site} (h : Inputs r f c m v op) : ChildInputs r f c m op := by
  cases op <;> simp only [Inputs,ChildInputs,Site.first,Site.second] at h ⊢
  · rw [h]
    exact encoded_canonical _
  · exact h.1.input
  · exact h.input
  · exact ⟨h.1.input,h.2.input⟩
  · exact ⟨h.1.input,h.2.input⟩

theorem Inputs.apply {op : Site} (h : Inputs r f c m v op)
    (frame : Frame f (op.dest r f c) m t) (result : ChildResult r f c m t op) :
    Applied r f c op m t v := by
  refine ⟨?_,frame⟩
  cases op <;> simp only [Inputs,ChildResult,Produced,Site.first,Site.second,Site.dest] at h result ⊢
  · rw [scalar_result result,h,decode_encodeValue]
  · rw [h.1.value,h.2] at result
    exact HasPoint.from_value result (Crypto.BlsG1Mul.reference_on_curve _ _ h.1.curve)
  · have e := neg_result h.canonical result
    rw [h.value] at e
    exact HasPoint.from_value e (Matches.neg (a := v.term) (b := v.term) ⟨h.curve,h.curve,rfl⟩).actual
  all_goals
    rw [Crypto.BlsG1Add.reference,h.1.value,h.2.value] at result
    exact HasPoint.from_value result (Crypto.BlsG1Add.add_on_curve _ _ h.1.curve h.2.curve)

#print axioms Inputs.apply
end Crypto.Kzg.G1Fft
