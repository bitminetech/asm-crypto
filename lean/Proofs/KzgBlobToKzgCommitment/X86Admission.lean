import Proofs.KzgBlobToKzgCommitment.X86Combination
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.G1Lincomb.X86_64

open Crypto.Baseline (Address Region)
open X86
open Session

structure CombinationImage (rom : Rom) (c : Context) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (instructions c.adx) c.base c.entry
  rights : Crypto.Poly1305.X86_64.CodeAuthority (instructions c.adx) c.base c.auth
  zero : rom (literal c)
  alignedZero : (literal c).base.toNat % 8 = 0
  loaded : Crypto.BlsG1Mul.Standard.RISCV64.InfinityModelLoaded (view c.entry) (literal c).base
  targets : ∀ op, canonical (receiver c.adx c.base op) = true
  imageCanonical : ∀ s : Cpu, SameImage rom c.entry s →
    CanonicalImage rom (receiver c.adx c.base .canonical) c.auth s
  imageAdd : c.adx = false → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .sum) → Add.Code rom (receiver c.adx c.base .sum) c.auth s
  imageAddADX : c.adx = true → ∀ s : Cpu, SameImage rom c.entry s →
    s.rip = (receiver c.adx c.base .sum) → AddADX.Code rom (receiver c.adx c.base .sum) c.auth s

end Crypto.Kzg.G1Lincomb.X86_64

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64
open Crypto.Baseline (Address Region)
open X86

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}
    {c : Invocation rom profile base s n}

def CombinationLoaded (c : Invocation rom profile base s n) : Prop :=
  ∀ u, SameImage rom profile base s u → u.rip = lincombBase base →
    G1Lincomb.X86_64.CombinationImage rom (nested profile c.authority u)

theorem admit_combination (h : AtCall c u) (a : LincombArgs base s u n)
    (image : CombinationLoaded c)
    (inputs : (buffers s n).combination.Inputs (G1Lincomb.X86_64.view u)) :
    G1Lincomb.X86_64.Admission rom (nested profile c.authority u) := by
  have load := image u h.fixed a.pc
  have eq : (nested profile c.authority u).req = (buffers s n).combination := a.request
  refine ⟨⟨?_,load.code,load.rights,?_,?_⟩,?_,h.live,?_,?_⟩
  · rw [eq]
    exact h.enough.toLayout
  · intro p hp
    rw [eq] at hp
    exact c.readable p (h.combination_read p hp)
  · intro p hp
    rw [eq] at hp

    obtain ⟨can,write⟩ := c.writable p (h.combination_write p hp)
    exact ⟨can,write,h.away_return p hp⟩
  · rw [eq]
    exact inputs
  · exact h.link_safe
  · refine ⟨?_,load.zero,load.alignedZero,load.loaded,?_,load.targets,load.imageCanonical,load.imageAdd,load.imageAddADX⟩
    · rw [eq]
      exact h.immutable
    · intro p hp
      exact c.readable p (.inl (.inr (.inr ⟨_,(.inr (.inr (.inl load.zero))),hp⟩)))

#print axioms admit_combination
end Crypto.Kzg.BlobToKzgCommitment.X86_64
