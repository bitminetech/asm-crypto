import Proofs.KzgG1Fft.X86Whole
import Proofs.KzgG1Fft.X86MulService
import Proofs.KzgG1Fft.X86ADXMulService
import Proofs.KzgG1Fft.X86ADXAddService

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)


open Session
abbrev Rom := Region → Prop

structure Installed (rom : Rom) (c : Context) : Prop where
  fixed : ∀ a, rom a → Immutable c.req c.frame a
  reversal : ReversalImage c
  targets : CanonicalCalls c
  imageCanonical : ∀ s : Cpu, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.adx c.base .canonical) c.auth s
  imageNeg : ∀ s : Cpu, SameImage rom c.entry s →
    NegImage rom c.adx (receiver c.adx c.base .neg) c.auth s
  imageAdd : c.adx = false → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .sum) → Add.Code rom (receiver c.adx c.base .sum) c.auth s
  imageMultiply : c.adx = false → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .mul) → Multiply.Code rom (receiver c.adx c.base .mul) c.auth s
  imageAddADX : c.adx = true → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .sum) → AddADX.Code rom (receiver c.adx c.base .sum) c.auth s
  imageMultiplyADX : c.adx = true → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .mul) → MultiplyADX.Code rom (receiver c.adx c.base .mul) c.auth s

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

theorem loadCanonical : CanonicalLoaded (j.storage i) := by
  intro b s same
  rw [Session.canonicalAt,j.adx_eq b,j.base_eq b]
  exact (i b).imageCanonical s same

theorem loadNeg : NegLoaded (j.storage i) := by
  intro b s same
  rw [Session.negAt,j.adx_eq b,j.base_eq b]
  exact (i b).imageNeg s same

theorem loadAdd : Add.Loaded (j.storage i) := by
  intro profile b s same eq
  rw [Session.Add.address,j.adx_eq b,j.base_eq b] at eq ⊢
  exact (i b).imageAdd (by rw [← j.adx_eq b];exact profile) s same eq

theorem loadMultiply : Multiply.Loaded (j.storage i) := by
  intro profile b s same eq
  rw [Session.Multiply.address,j.adx_eq b,j.base_eq b] at eq ⊢
  exact (i b).imageMultiply (by rw [← j.adx_eq b];exact profile) s same eq

theorem loadAddADX : AddADX.Loaded (j.storage i) := by
  intro profile b s same eq
  rw [Session.AddADX.address,j.adx_eq b,j.base_eq b] at eq ⊢
  exact (i b).imageAddADX (by rw [← j.adx_eq b];exact profile) s same eq

theorem loadMultiplyADX : MultiplyADX.Loaded (j.storage i) := by
  intro profile b s same eq
  rw [Session.MultiplyADX.address,j.adx_eq b,j.base_eq b] at eq ⊢
  exact (i b).imageMultiplyADX (by rw [← j.adx_eq b];exact profile) s same eq
end Joint

namespace Session

private def prices (n0 n1 n2 n3 n4 n5 : Nat) := 100 + n0 + n1 + n2 + n3 + n4 + n5
private theorem covered (n0 n1 n2 n3 n4 n5 : Nat) :
    100 ≤ prices n0 n1 n2 n3 n4 n5 ∧
    7 + n0 ≤ prices n0 n1 n2 n3 n4 n5 ∧
    7 + n1 ≤ prices n0 n1 n2 n3 n4 n5 ∧
    7 + n2 ≤ prices n0 n1 n2 n3 n4 n5 ∧
    7 + n3 ≤ prices n0 n1 n2 n3 n4 n5 ∧
    7 + n4 ≤ prices n0 n1 n2 n3 n4 n5 ∧
    7 + n5 ≤ prices n0 n1 n2 n3 n4 n5 := by
  unfold prices
  omega

def price := prices (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)

theorem enough : 100 ≤ price :=
  (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).1

structure Links {w : Session} (a : Family w) : Prop where
  bound : a.cost = price
  linkCanonical : Canonical.Embed a
  linkNeg : Neg.Embed a
  linkAdd : Add.Embed a
  linkMultiply : Multiply.Embed a
  linkAddADX : AddADX.Embed a
  linkMultiplyADX : MultiplyADX.Embed a

end Session

namespace Joint
variable (j : Joint) {rom : Rom} (i : ∀ b, Installed rom (j.ctx b))

include i in
theorem callees (a : Family j.session) (l : Links a) : a.Callees := by
  have leCanonical : 7 + Canonical.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).2.1
  have leNeg : 7 + Neg.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).2.2.1
  have leAdd : 7 + Add.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).2.2.2.1
  have leMultiply : 7 + Multiply.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).2.2.2.2.1
  have leAddADX : 7 + AddADX.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).2.2.2.2.2.1
  have leMultiplyADX : 7 + MultiplyADX.cost ≤ a.cost := by
    rw [l.bound]
    exact (covered (Canonical.cost) (Neg.cost) (Add.cost) (Multiply.cost) (AddADX.cost) (MultiplyADX.cost)).2.2.2.2.2.2
  refine Family.services (i false).targets.target (j.storage i)
    (Canonical.service (j.loadCanonical i) l.linkCanonical leCanonical) ?_
    (Neg.service (j.loadNeg i) l.linkNeg leNeg) ?_ ?_
  · cases e : j.session.adx with
    | false => exact Multiply.service e (j.loadMultiply i) l.linkMultiply leMultiply
    | true => exact MultiplyADX.service e (j.loadMultiplyADX i) l.linkMultiplyADX leMultiplyADX
  · cases e : j.session.adx with
    | false => exact Add.service (.inl rfl) e (j.loadAdd i) l.linkAdd leAdd
    | true => exact AddADX.service (.inl rfl) e (j.loadAddADX i) l.linkAddADX leAddADX
  · cases e : j.session.adx with
    | false => exact Add.service (.inr rfl) e (j.loadAdd i) l.linkAdd leAdd
    | true => exact AddADX.service (.inr rfl) e (j.loadAddADX i) l.linkAddADX leAddADX

#print axioms callees
end Joint

end Crypto.Kzg.G1Fft.X86_64
