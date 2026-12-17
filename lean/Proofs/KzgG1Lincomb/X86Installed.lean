import Proofs.KzgG1Lincomb.X86Joint
import Proofs.KzgG1Lincomb.X86Routes

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Session
abbrev Rom := Region → Prop

structure Installed (rom : Rom) (c : Context) : Prop where
  fixed : ∀ a, rom a → Immutable c.req c.frame a
  zero : rom (literal c)
  alignedZero : (literal c).base.toNat % 8 = 0
  loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityModelLoaded (view c.entry) (literal c).base
  access : ∀ p, (literal c).Contains p → canonical p = true ∧ c.auth.readable p
  targets : ∀ op, canonical (receiver c.adx c.base op) = true
  imageCanonical : ∀ s : Cpu, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.adx c.base .canonical) c.auth s
  imageAdd : c.adx = false → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .sum) → Add.Code rom (receiver c.adx c.base .sum) c.auth s
  imageAddADX : c.adx = true → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .sum) → AddADX.Code rom (receiver c.adx c.base .sum) c.auth s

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

theorem loadAdd : Add.Loaded (j.storage i) := by
  intro profile b s same eq
  rw [Session.Add.address,j.adx_eq b,j.base_eq b] at eq ⊢
  exact (i b).imageAdd (by rw [← j.adx_eq b];exact profile) s same eq

theorem loadAddADX : AddADX.Loaded (j.storage i) := by
  intro profile b s same eq
  rw [Session.AddADX.address,j.adx_eq b,j.base_eq b] at eq ⊢
  exact (i b).imageAddADX (by rw [← j.adx_eq b];exact profile) s same eq

include i in
theorem shared : j.session.Shared := by
  refine ⟨?_,(i false).fixed _ (i false).zero,(i false).alignedZero,?_,?_,by change 24 + 48 ≤ 88; decide⟩
  · rintro (_|_)
    · rfl
    · exact j.same.scalars.symm
  · intro b
    rw [j.literal_eq b]
    exact (i b).loaded
  · intro b
    rw [j.literal_eq b]
    exact (i b).access

include i in
theorem execute :
    ∃ T, (network j.session).Travel j.session.captured T (network j.session).bodyCost ∧
      ∀ b, Answer (j.ctx b) (T b) :=
  j.run _ (j.shared i) ⟨by change 8 ≤ 1392; decide,(i false).targets⟩
    (Session.callees (connections _) (j.loadCanonical i) (j.loadAdd i) (j.loadAddADX i) (i false).targets)

#print axioms execute
end Joint
end Crypto.Kzg.G1Lincomb.X86_64
