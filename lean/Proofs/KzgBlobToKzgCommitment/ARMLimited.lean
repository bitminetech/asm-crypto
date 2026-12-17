import Proofs.KzgBlobToKzgCommitment.ARMAdmission
import Proofs.KzgBlobToKzgCommitment.Shield
import Proofs.KzgG1Lincomb.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64
open Crypto.Baseline (Address Region)
open Arm64 (State)

variable {rom : Region → Prop} {base : Word} {s u : State} {n : Nat}
    {c : Invocation rom base s n}


open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view_reg view_mem)

def loan (_ : Invocation rom base s n) := shield (scope rom base s n) (localFrame s)
noncomputable def limited (c : Invocation rom base s n) (u : State) :=
  Crypto.BlsFp12Mul.ARM64.view (loan c) u

theorem loan_route (h : AtCall c u) : Delegated (scope rom base s n) (loan c) :=
  shield_route (fun p hp => .inl (h.parent.local_inside p hp))

theorem limited_req (a : LincombArgs base s u n) (c : Invocation rom base s n) :
    (nested (limited c u)).req = (buffers s n).combination := by
  change G1Lincomb.ARM64.request (limited c u) 4096 168232 = _
  simpa only [limited,G1Lincomb.ARM64.request,view_reg] using a.request

theorem limited_read (h : AtCall c u) (p : Address) (hp : (scope rom base s n).protected p) :
    (limited c u).mem.canRead p 1 = true :=
  restrict_byte_read (shield_read hp) (h.read p hp)

theorem limited_write (h : AtCall c u) (p : Address)
    (hp : (buffers s n).combination.writable p ∨ (G1Lincomb.ARM64.layoutAt u).area.Contains p) :
    (limited c u).mem.canWrite p 1 = true := by
  have own := h.combination_write p hp
  refine restrict_byte_write (sc := loan c) ⟨own,?_⟩ (h.write p own)
  intro hit
  rcases hp with a | a
  · exact c.mapping.stackStorage p ⟨h.parent.local_inside p hit,h.ready.combination_writes p a⟩
  · exact h.combination_separate p ⟨a,hit⟩

def LinearImage (c : Invocation rom base s n) : Prop :=
  ∀ u, SameImage rom base s u → u.pc = lincombBase base →
    G1Lincomb.ARM64.CombinationImage rom (nested (limited c u))

theorem admit_limited (h : AtCall c u) (a : LincombArgs base s u n)
    (image : LinearImage c)
    (inputs : (buffers s n).combination.Inputs (G1Lincomb.ARM64.view (limited c u))) :
    G1Lincomb.ARM64.Admission rom (nested (limited c u)) := by
  have load := image u h.fixed a.pc
  have eq : (nested (limited c u)).req = (buffers s n).combination := limited_req a c
  refine ⟨⟨?_,load.code,?_,?_⟩,?_,h.live,?_,?_⟩
  · rw [eq]
    exact h.enough.toLayout
  · intro p hp
    rw [eq] at hp
    exact limited_read h p (h.combination_read p hp)
  · intro p hp
    rw [eq] at hp
    exact limited_write h p hp
  · rw [eq]
    exact inputs

  · constructor
    change u.spAligned = true
    simp [Arm64.State.spAligned,Crypto.Kzg.RootsOfUnity.Qualified.ARM64.aligned_mask h.align]
  · refine ⟨?_,load.zero,load.alignedZero,load.loaded,?_,load.aligned,load.imageCanonical,load.imageAdd⟩
    · rw [eq]
      exact h.immutable
    · intro p hp
      exact limited_read h p (.inl (.inr (.inr ⟨_,(.inr (.inr load.zero)),hp⟩)))

#print axioms admit_limited
end Crypto.Kzg.BlobToKzgCommitment.ARM64
