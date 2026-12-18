import Proofs.BlsSimpleSwu.ARMExceptional
import Proofs.BlsSimpleSwu.ARMNegValue
import Proofs.BlsSimpleSwu.ARMScalarAdmission

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.BlsFp6Mul (product product_reduced add_reduced fromFp2 reduced)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime)

variable {base : Address} {s t u v : State}

def ratio := product (negate (fromFp2 Bprime)) (invert (fromFp2 Aprime))

theorem Decision.regular_start {origin : State} (d : Decision base origin s)
    (nz : special origin = false) : LocalState base origin s 236 := by
  have state := d.toLocalState
  rw [nz] at state
  exact state

theorem negB_ready (c : Invocation base) (d : Decision base c.cpu s) (nz : special c.cpu = false) :
    NegReady base c.cpu s .constantB := by
  refine ⟨(d.regular_start nz).cursor,d.context,?_⟩
  rw [Negation.source, coefficient_read c d.context]
  exact encoded_reduced Bprime

structure BeforeInvA (base : Address) (origin current : State) : Prop extends
    InverseReady base origin current .invA where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  den : read (layout base origin) current.mem (.work 3) = denominator (scaled (parameter origin))
  neg : read (layout base origin) current.mem (.work 4) = negate (fromFp2 Bprime)

theorem before_invA (c : Invocation base) (d : Decision base c.cpu s)
    (w : Wrote base c.cpu s t .negB 4 (Negation.constantB.result base c.cpu s)) :
    BeforeInvA base c.cpu t := by
  refine ⟨⟨w.toLocalState,?_⟩,(w.other c (.work 1) (by decide)).trans d.scale,
    (w.other c (.work 3) (by decide)).trans d.value,?_⟩
  · rw [Inversion.lhs,coefficient_read c w.context]; exact encoded_reduced Aprime
  · rw [w.value,Negation.result,Negation.source,coefficient_read c d.context]; rfl

structure BeforeRatio (base : Address) (origin current : State) : Prop extends
    MulReady base origin current .ratio where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  den : read (layout base origin) current.mem (.work 3) = denominator (scaled (parameter origin))
  neg : read (layout base origin) current.mem (.work 4) = negate (fromFp2 Bprime)
  inv : read (layout base origin) current.mem (.work 7) = invert (fromFp2 Aprime)

theorem before_ratio (c : Invocation base) (h : BeforeInvA base c.cpu s)
    (w : Wrote base c.cpu s t .invA 7 (Inversion.invA.result base c.cpu s)) :
    BeforeRatio base c.cpu t := by
  have neg := (w.other c (.work 4) (by decide)).trans h.neg
  have inv := w.value
  rw [Inversion.result, Inversion.lhs, coefficient_read c h.context] at inv
  refine ⟨⟨w.toLocalState,?_,?_⟩,(w.other c (.work 1) (by decide)).trans h.scale,
    (w.other c (.work 3) (by decide)).trans h.den, neg, inv⟩
  · rw [Times.lhs, neg]; exact negate_reduced _
  · rw [Times.rhs, inv]; exact invert_reduced _ (encoded_reduced Aprime)

structure BeforeInvDen (base : Address) (origin current : State) : Prop extends
    InverseReady base origin current .invDen where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  den : read (layout base origin) current.mem (.work 3) = denominator (scaled (parameter origin))
  multiplier : read (layout base origin) current.mem (.work 8) = ratio

theorem before_invDen (c : Invocation base) (h : BeforeRatio base c.cpu s)
    (w : Wrote base c.cpu s t .ratio 8 (Times.ratio.result base c.cpu s)) :
    BeforeInvDen base c.cpu t := by
  have den := (w.other c (.work 3) (by decide)).trans h.den
  refine ⟨⟨w.toLocalState,?_⟩,(w.other c (.work 1) (by decide)).trans h.scale,den,?_⟩
  · rw [Inversion.lhs,den]; exact add_reduced _ _
  · rw [w.value,Times.result,Times.lhs,Times.rhs,h.neg,h.inv,ratio]

structure BeforeOne (base : Address) (origin current : State) : Prop extends
    ScalarReady base origin current where
  scale : read (layout base origin) current.mem (.work 1) = scaled (parameter origin)
  inv : read (layout base origin) current.mem (.work 7) = invert (denominator (scaled (parameter origin)))
  multiplier : read (layout base origin) current.mem (.work 8) = ratio

theorem before_one (c : Invocation base) (h : BeforeInvDen base c.cpu s)
    (w : Wrote base c.cpu s t .invDen 7 (Inversion.invDen.result base c.cpu s)) :
    BeforeOne base c.cpu t := by
  have inv := w.value
  rw [Inversion.result, Inversion.lhs, h.den] at inv
  refine ⟨⟨w.toLocalState,?_⟩,(w.other c (.work 1) (by decide)).trans h.scale,inv,
    (w.other c (.work 8) (by decide)).trans h.multiplier⟩
  rw [inv]; exact invert_reduced _ (add_reduced _ _)

#print axioms Decision.regular_start
#print axioms negB_ready
#print axioms before_invA
#print axioms before_ratio
#print axioms before_invDen
#print axioms before_one

end Crypto.BlsSimpleSwu.ARM64
