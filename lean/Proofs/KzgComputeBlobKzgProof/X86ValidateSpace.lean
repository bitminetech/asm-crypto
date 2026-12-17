import Proofs.KzgValidateG1.X86Equal
import Proofs.KzgComputeBlobKzgProof.X86ValidateLaunch
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s u : Cpu} {n : Nat}

variable {profile : Profile}
def Profile.adx : Profile → Bool
  | .baseline => false
  | .sha => true

theorem rom_listed {r : Region} (hit : rom r) : Fixed rom profile base s r :=
  .inr (.inr (.inl hit))

namespace ValidateArgs
variable (args : ValidateArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.KzgValidateG1.X86_64.workStack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 2568).Contains p → _
  rw [args.stack]
  exact stack_child (used := 64) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.KzgValidateG1.X86_64.workStack u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 2568).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 64) h.enough (by decide)

theorem input_area : Crypto.BlsG1Uncompress.X86_64.callerInput u = (buffers s n).encoded := by
  unfold Crypto.BlsG1Uncompress.X86_64.callerInput
  rw [args.input]
  rfl

theorem output_area : Crypto.KzgValidateG1.X86_64.output u = (buffers s n).point := by
  unfold Crypto.KzgValidateG1.X86_64.output
  rw [args.point]
  rfl

variable {c : Invocation rom profile base s n} (h : AtCall c u)
include h

theorem point_inside : ∀ p, (Crypto.KzgValidateG1.X86_64.output u).Contains p → (buffers s n).scratch.Contains p := by
  rw [args.output_area]
  exact h.ready.point_inside

theorem stack_point : (Crypto.KzgValidateG1.X86_64.workStack u).Disjoint (Crypto.KzgValidateG1.X86_64.output u) :=
  Crypto.HMACSHA256.disjoint_subsets c.mapping.stackStorage (args.inside h.parent) (args.point_inside h)

theorem exclusive (p : Address) :
    (Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u).exclusive p → (scope rom profile base s n).exclusive p := by
  rintro (st | out)
  · exact .inl (args.inside h.parent p st)
  · exact .inr (.inl (args.point_inside h p out))

theorem key_shared (p : Address) (hit : (Crypto.BlsG1Uncompress.X86_64.callerInput u).Contains p) :
    (scope rom profile base s n).shared p :=
  .inr (.inr (.inl (args.input_area ▸ hit)))

end ValidateArgs

def ValidateText (profile : Profile) (base p : Val) :=
  Crypto.KzgValidateG1.X86_64.codeAt profile.adx (validateBase base) p ∨
    Crypto.BlsKeyValidatePoint.X86_64.literalAt profile.adx (Crypto.KzgValidateG1.X86_64.pointBase (validateBase base)) p

def CoversValidate (rom : Region → Prop) (profile : Profile) (base : Val) :=
  ∀ p, ValidateText profile base p → ∃ r, rom r ∧ r.Contains p

variable {c : Invocation rom profile base s n} (h : AtCall c u) (args : ValidateArgs base s u n)
    (covered : CoversValidate rom profile base)
include h args covered

theorem ValidateArgs.classify (p : Val) (hit : (Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u).shared p) :
    (scope rom profile base s n).shared p ∨ (incoming u).Contains p := by
  have static (hit : ValidateText profile base p) : (scope rom profile base s n).shared p := by
    obtain ⟨r,fixed,mem⟩ := covered p hit
    exact .inr (.inr (.inr ⟨r,rom_listed fixed,mem⟩))
  rcases hit with code | lit | input | link
  · exact .inl (static (.inl code))
  · exact .inl (static (.inr lit))
  · exact .inl (args.key_shared h p input)
  · exact .inr link

theorem ValidateArgs.delegate :
    Delegated (scope rom profile base s n) (Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u) := by
  refine ⟨?_,args.exclusive h⟩
  intro p v
  rcases args.classify h covered p v with kept | slot
  · exact .inl kept
  · exact .inr (.inl (h.parent.link_inside h.stack p slot))

theorem ValidateArgs.apart (p : Val) (owned : (Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u).exclusive p) :
    ¬(Crypto.KzgValidateG1.X86_64.scopeAt profile.adx (validateBase base) u).shared p := by
  intro hit
  rcases args.classify h covered p hit with shared | slot
  · exact c.mapping.apart p shared (args.exclusive h p owned)
  rcases owned with st | out
  · exact args.separate h.parent p ⟨st,h.incoming_inside p slot⟩
  · exact c.mapping.stackStorage p ⟨h.parent.link_inside h.stack p slot,args.point_inside h p out⟩

#print axioms ValidateArgs.apart
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
