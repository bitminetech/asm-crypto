import Proofs.KzgVerifyImpl.PointSteps
import Proofs.BlsG1Mul.RISCVStandardCanonical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (pointRegion readPoint point_value decode_coordinates)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.Poly1305 (Word)

variable {l : Layout} {k : Stack} {m : Arm64.Memory} {arg : Input} {depth : Nat}

structure AddInputs (l : Layout) (k : Stack) (m : Arm64.Memory) (d : BlsG1Add.Layout) (depth : Nat) : Prop where
  sourceValid : ∀ b, (pointRegion (source d b)).Valid
  disjoint : ∀ b, (pointRegion d.destination).Disjoint (pointRegion (source d b))
  stackSource : ∀ b, (stackRegion k.child depth).Disjoint (pointRegion (source d b))
  aligned : ∀ b, (source d b).toNat % 8 = 0
  canonical : ∀ b i, inputValue d m b i < modulus

theorem AfterMulP.inputs (d : AfterMulP l m arg) (v : Space l k) (fit : depth ≤ k.depth)
    (r : BlsG1Add.Layout) (x : r.first = l.area) (y : r.second = l.work) (z : r.destination = l.p) :
    AddInputs l k m r depth := by
  have a := v.layout
  have points (b : Bool) : BlsG1Neg.Valid (readPoint m (BlsG1Add.source r b)) := by
    cases b
    · change BlsG1Neg.Valid (readPoint m r.first)
      rw [x];exact d.source.commitment.canonical
    · change BlsG1Neg.Valid (readPoint m r.second)
      rw [y];exact d.product.canonical
  constructor
  · intro b
    cases b <;> simp only [BlsG1Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact a.extent .commitment
    · exact (a.headSlot .work 144 (by decide)).1
  · intro b
    cases b <;> simp only [BlsG1Add.source,Bool.false_eq_true,↓reduceIte,x,y,z]
    · exact a.splitHeads .p .commitment 144 144 (by decide) (by decide) (by decide)
    · exact a.splitHeads .p .work 144 144 (by decide) (by decide) (by decide)
  · intro b
    cases b <;> simp only [BlsG1Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact v.away fit .commitment 144 (by decide)
    · exact v.away fit .work 144 (by decide)
  · intro b
    cases b <;> simp only [BlsG1Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact a.aligned .commitment
    · exact a.aligned .work
  · intro b i
    exact Crypto.BlsG1Mul.Standard.RISCV64.canonical_point_value
      ((point_value m (BlsG1Add.source r b)).trans (decode_coordinates _ (points b)).symm) i

#print axioms AfterMulP.inputs

end Crypto.Kzg.VerifyImpl
