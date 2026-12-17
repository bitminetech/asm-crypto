import Proofs.KzgG1Lincomb.ARMJoint
import Proofs.KzgG1Lincomb.ARMRoutes

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Session
abbrev Rom := Region → Prop

structure Installed (rom : Rom) (c : Context) : Prop where
  fixed : ∀ a, rom a → Immutable c.req c.frame a
  zero : rom (literal c)
  alignedZero : (literal c).base.toNat % 8 = 0
  loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityModelLoaded (view c.entry) (literal c).base
  access : ∀ p, (literal c).Contains p → c.entry.mem.canRead p 1 = true
  aligned : c.base.toNat % 4 = 0
  imageCanonical : ∀ s : State, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.base .canonical) s
  imageAdd : ∀ s : State, SameImage rom c.entry s →
    s.pc = (receiver c.base .sum) → Add.Code rom (receiver c.base .sum) s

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

theorem loadAdd : Add.Loaded (j.storage i) := by
  intro b s same eq
  rw [Session.Add.address,j.base_eq b] at eq ⊢
  exact (i b).imageAdd s same eq

include i in
theorem shared : j.session.Shared := by
  refine ⟨?_,(i false).fixed _ (i false).zero,(i false).alignedZero,?_⟩
  · rintro (_|_)
    · rfl
    · exact j.same.scalars.symm
  · intro b
    rw [j.literal_eq b]
    exact (i b).loaded

include i in
theorem execute :
    ∃ T, (network j.session).Travel j.session.captured T (network j.session).bodyCost ∧
      ∀ b, Answer (j.ctx b) (T b) :=
  j.run _ (j.shared i) ⟨by change 8 ≤ 1424; decide⟩
    (Session.callees (connections _) (j.loadCanonical i) (j.loadAdd i))

#print axioms execute
end Joint
end Crypto.Kzg.G1Lincomb.ARM64
