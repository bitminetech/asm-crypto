import Proofs.KzgVerifyBlobKzgProofBatch.DifferenceStep
import Proofs.KzgVerifyImpl.AddInputs

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Addition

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
open Differences (dest multiple cm)
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (pointRegion readPoint point_value decode_coordinates decode onCurve)
open Crypto.BlsFpNeg (modulus)

def first (p : Bool) (_n i : Nat) := if p then 524640 else 532480 + 144 * i
def second (p : Bool) := if p then 524496 else 524928
def output (p : Bool) (n i : Nat) := if p then 525368 else cm n i

def left (r : Region) (n i : Nat) (p : Bool) := slot r (first p n i) 144
def right (r : Region) (p : Bool) := slot r (second p) 144
def result (r : Region) (n i : Nat) (p : Bool) := slot r (output p n i) 144

variable {r k : Region} {n i cap : Nat} {p : Bool} {m : Arm64.Memory} {u v : Point}
    {d : BlsG1Add.Layout}

structure Inputs (r : Region) (n i : Nat) (p : Bool) (m : Arm64.Memory) (u v : Point) : Prop where
  index : p = false → i < n
  one : HasPoint m (left r n i p) u
  two : HasPoint m (right r p) v

structure Space (r k : Region) (n i : Nat) (p : Bool) (m : Arm64.Memory) (d : BlsG1Add.Layout) : Prop where
  sourceValid : ∀ b, (pointRegion (source d b)).Valid
  disjoint : ∀ b, (pointRegion d.destination).Disjoint (pointRegion (source d b))
  stackSource : ∀ b, k.Disjoint (pointRegion (source d b))
  aligned : ∀ b, (source d b).toNat % 8 = 0
  canonical : ∀ b j, inputValue d m b j < modulus
  curves : onCurve (decode (readPoint m d.first)) ∧ onCurve (decode (readPoint m d.second))
  out : Usable r (output p n i) 144

theorem Inputs.space (h : Inputs r n i p m u v) (ready : Ready r cap n) (far : k.Disjoint r)
    (x : d.first = (left r n i p).base) (y : d.second = (right r p).base)
    (z : d.destination = (result r n i p).base) : Space r k n i p m d := by
  have room := ready.space
  have lt := h.index
  have ok : Usable r (first p n i) 144 ∧ Usable r (second p) 144 ∧ Usable r (output p n i) 144 := by
    refine ⟨ready.usable _ _ ?_ ?_,ready.usable _ _ ?_ ?_,ready.usable _ _ ?_ ?_⟩ <;>
      cases p <;> simp [first,second,output,cm] at lt ⊢ <;> omega
  obtain ⟨l,r',o⟩ := ok
  have points (b : Bool) : BlsG1Neg.Valid (readPoint m (source d b)) := by
    cases b
    · change BlsG1Neg.Valid (readPoint m d.first)
      rw [x];exact h.one.canonical
    · change BlsG1Neg.Valid (readPoint m d.second)
      rw [y];exact h.two.canonical
  constructor
  · intro b
    cases b <;> simp only [source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact l.valid
    · exact r'.valid
  · intro b q hit
    rw [z] at hit
    have fit : 8 + output p n i + 144 ≤ r.bytes := by
      cases p <;> simp [output,cm] at lt ⊢ <;> omega
    cases b <;> simp only [source,Bool.false_eq_true,↓reduceIte,x,y] at hit
    · exact ready.separate (a := first p n i) (al := 144)
        (by cases p <;> simp [first,output,cm] at lt ⊢; omega) fit q hit.symm
    · exact ready.separate (a := second p) (al := 144)
        (by cases p <;> simp [second,output,cm]; omega) fit q hit.symm
  · intro b q hit
    apply far q
    refine ⟨hit.1,?_⟩
    cases b <;> simp only [source,Bool.false_eq_true,↓reduceIte,x,y] at hit
    · exact l.inside q hit.2
    · exact r'.inside q hit.2
  · intro b
    cases b <;> simp only [source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact l.aligned
    · exact r'.aligned
  · intro b j
    exact Crypto.BlsG1Mul.Standard.RISCV64.canonical_point_value
      ((point_value m (source d b)).trans (decode_coordinates _ (points b)).symm) j
  · rw [x,y,h.one.value,h.two.value]
    exact ⟨h.one.curve,h.two.curve⟩
  · exact o

#print axioms Inputs.space

end Crypto.Kzg.VerifyBlobKzgProofBatch.Addition
