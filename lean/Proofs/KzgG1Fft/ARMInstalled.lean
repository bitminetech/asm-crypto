import Proofs.KzgG1Fft.ARMWhole
import Proofs.KzgG1Fft.ARMMulService

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


open Session
abbrev Rom := Region → Prop

structure Installed (rom : Rom) (c : Context) : Prop where
  fixed : ∀ a, rom a → Immutable c.req c.frame a
  reversal : ReversalImage c
  aligned : c.base.toNat % 4 = 0
  imageCanonical : ∀ s : State, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.base .canonical) s
  imageNeg : ∀ s : State, SameImage rom c.entry s →
    NegImage rom (receiver c.base .neg) s
  imageAdd : ∀ s : State, SameImage rom c.entry s →
    s.pc = (receiver c.base .sum) → Add.Code rom (receiver c.base .sum) s
  imageMultiply : ∀ s : State, SameImage rom c.entry s →
    s.pc = (receiver c.base .mul) → Multiply.Code rom (receiver c.base .mul) s

structure Admission (rom : Rom) (c : Context) : Prop where
  ready : Ready c c.entry
  inputs : c.req.Inputs (view c.entry)
  alive : Live c.entry
  link : Link c
  images : Installed rom c

namespace Joint
variable (j : Joint) {rom : Rom} (i : ∀ b, Installed rom (j.ctx b))

def storage : Storage j.session where
  rom := rom
  fixed := (i false).fixed
  room := Nat.le_refl _
  aligned := (i false).aligned

theorem loadCanonical : CanonicalLoaded (j.storage i) := by
  intro b s same
  rw [Session.canonicalAt,j.base_eq b]
  exact (i b).imageCanonical s same

theorem loadNeg : NegLoaded (j.storage i) := by
  intro b s same
  rw [Session.negAt,j.base_eq b]
  exact (i b).imageNeg s same

theorem loadAdd : Add.Loaded (j.storage i) := by
  intro b s same eq
  rw [Session.Add.address,j.base_eq b] at eq ⊢
  exact (i b).imageAdd s same eq

theorem loadMultiply : Multiply.Loaded (j.storage i) := by
  intro b s same eq
  rw [Session.Multiply.address,j.base_eq b] at eq ⊢
  exact (i b).imageMultiply s same eq
end Joint

namespace Session

private def prices (n0 n1 n2 n3 : Nat) := 100 + n0 + n1 + n2 + n3
private theorem covered (n0 n1 n2 n3 : Nat) :
    100 ≤ prices n0 n1 n2 n3 ∧
    7 + n0 ≤ prices n0 n1 n2 n3 ∧
    7 + n1 ≤ prices n0 n1 n2 n3 ∧
    7 + n2 ≤ prices n0 n1 n2 n3 ∧
    7 + n3 ≤ prices n0 n1 n2 n3 := by
  unfold prices
  omega

def price := prices (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost)

theorem enough : 100 ≤ price :=
  (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost)).1

structure Links {w : Session} (a : Family w) : Prop where
  bound : a.cost = price
  linkCanonical : Canonical.Embed a
  linkNeg : Neg.Embed a
  linkAdd : Add.Embed a
  linkMultiply : Multiply.Embed a

end Session

namespace Joint
variable (j : Joint) {rom : Rom} (i : ∀ b, Installed rom (j.ctx b))

include i in
theorem callees (a : Family j.session) (l : Links a) : a.Callees := by
  have leCanonical : 7 + Canonical.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost)).2.1
  have leNeg : 7 + Neg.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost)).2.2.1
  have leAdd : 7 + Add.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost)).2.2.2.1
  have leMultiply : 7 + Multiply.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost)).2.2.2.2
  refine Family.services
    (Canonical.service (j.loadCanonical i) l.linkCanonical leCanonical) ?_
    (Neg.service (j.loadNeg i) l.linkNeg leNeg) ?_ ?_
  · exact Multiply.service (j.loadMultiply i) l.linkMultiply leMultiply
  · exact Add.service (.inl rfl) (j.loadAdd i) l.linkAdd leAdd
  · exact Add.service (.inr rfl) (j.loadAdd i) l.linkAdd leAdd

#print axioms callees
end Joint

end Crypto.Kzg.G1Fft.ARM64
