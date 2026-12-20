import Proofs.KzgVerifyImpl.PointSteps

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl

open Crypto.BlsG2Add (source inputValue)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsMillerLoop (Stack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp6Mul (reduced)

variable {l : Layout} {k : Stack} {m : Arm64.Memory} {arg : Input} {depth : Nat}

structure TwistInputs (k : Stack) (m : Arm64.Memory) (d : BlsG2Add.Layout) (depth : Nat) : Prop where
  sourceValid : ∀ b, (pointRegion (source d b)).Valid
  disjoint : ∀ b, (pointRegion d.destination).Disjoint (pointRegion (source d b))
  stackSource : ∀ b, (stackRegion k.child depth).Disjoint (pointRegion (source d b))
  aligned : ∀ b, (source d b).toNat % 8 = 0
  canonical : ∀ b i, reduced (inputValue d m b i)

theorem AfterMulQ.inputs (d : AfterMulQ l m arg) (v : Space l k) (fit : depth ≤ k.depth)
    (r : BlsG2Add.Layout) (x : r.first = l.setup) (y : r.second = l.work) (z : r.destination = l.q) :
    TwistInputs k m r depth := by
  have a := v.layout
  have points (b : Bool) : BlsG2Mul.Canonical m (BlsG2Add.source r b) := by
    cases b <;> simp only [BlsG2Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact d.source.setup.canonical
    · exact d.product.canonical
  constructor
  · intro b
    cases b <;> simp only [BlsG2Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact a.key
    · exact (a.headSlot .work 288 (by decide)).1
  · intro b
    cases b <;> simp only [BlsG2Add.source,Bool.false_eq_true,↓reduceIte,x,y,z]
    · exact fun p hit => a.keyState p ⟨hit.2,a.inside .q p ((a.headSlot .q 288 (by decide)).2 p hit.1)⟩
    · exact a.splitHeads .q .work 288 288 (by decide) (by decide) (by decide)
  · intro b
    cases b <;> simp only [BlsG2Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact fun p hit => v.key p ⟨Stack.child_in v.room fit p hit.1,hit.2⟩
    · exact v.away fit .work 288 (by decide)
  · intro b
    cases b <;> simp only [BlsG2Add.source,Bool.false_eq_true,↓reduceIte,x,y]
    · exact a.setupAligned
    · exact a.aligned .work
  · exact fun b i => points b i

#print axioms AfterMulQ.inputs

end Crypto.Kzg.VerifyImpl
