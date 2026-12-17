import Proofs.KzgValidateG1.ARMEqual
import Proofs.KzgComputeBlobKzgProof.ARMValidateLaunch
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s u : State} {n : Nat}

theorem rom_listed {r : Region} (hit : rom r) : Fixed rom base s r :=
  .inr (.inr hit)

namespace ValidateArgs
variable (args : ValidateArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.KzgValidateG1.ARM64.stack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 2736).Contains p → _
  rw [args.stack]
  exact stack_child (used := 96) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.KzgValidateG1.ARM64.stack u).Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 2736).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 96) h.enough (by decide)

theorem input_area : Crypto.BlsG1Uncompress.ARM64.input u = (buffers s n).encoded := by
  unfold Crypto.BlsG1Uncompress.ARM64.input
  rw [args.input]
  rfl

theorem output_area : Crypto.KzgValidateG1.ARM64.output u = (buffers s n).point := by
  unfold Crypto.KzgValidateG1.ARM64.output
  rw [args.point]
  rfl

variable {c : Invocation rom base s n} (h : AtCall c u)
include h

theorem point_inside : ∀ p, (Crypto.KzgValidateG1.ARM64.output u).Contains p → (buffers s n).scratch.Contains p := by
  rw [args.output_area]
  exact h.ready.point_inside

theorem stack_point : (Crypto.KzgValidateG1.ARM64.stack u).Disjoint (Crypto.KzgValidateG1.ARM64.output u) :=
  Crypto.HMACSHA256.disjoint_subsets c.mapping.stackStorage (args.inside h.parent) (args.point_inside h)

theorem exclusive (p : Address) :
    (Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u).exclusive p → (scope rom base s n).exclusive p := by
  rintro (st | out)
  · exact .inl (args.inside h.parent p st)
  · exact .inr (.inl (args.point_inside h p out))

theorem key_shared (p : Address) (hit : (Crypto.BlsG1Uncompress.ARM64.input u).Contains p) :
    (scope rom base s n).shared p :=
  .inr (.inr (.inl (args.input_area ▸ hit)))

end ValidateArgs

/-- Immutable validation code and constants, excluding the dynamic input. -/
def ValidateText (base p : Word) : Prop :=
  ∃ u : State, (Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u).shared p ∧ ¬(Crypto.BlsG1Uncompress.ARM64.input u).Contains p

def CoversValidate (rom : Region → Prop) (base : Word) :=
  ∀ p, ValidateText base p → ∃ r, rom r ∧ r.Contains p

variable {c : Invocation rom base s n} (h : AtCall c u) (args : ValidateArgs base s u n)
    (covered : CoversValidate rom base)
include h args covered

theorem ValidateArgs.classify (p : Address) (hit : (Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u).shared p) :
    (scope rom base s n).shared p := by
  by_cases key : (Crypto.BlsG1Uncompress.ARM64.input u).Contains p
  · exact args.key_shared h p key
  obtain ⟨r,fixed,mem⟩ := covered p ⟨u,hit,key⟩
  exact .inr (.inr (.inr ⟨r,rom_listed fixed,mem⟩))

theorem ValidateArgs.delegate :
    Delegated (scope rom base s n) (Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u) :=
  ⟨fun p hit => .inl (args.classify h covered p hit),args.exclusive h⟩

theorem ValidateArgs.apart (p : Address) (owned : (Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u).exclusive p) :
    ¬(Crypto.KzgValidateG1.ARM64.scopeAt (validateBase base) u).shared p :=
  fun hit => c.mapping.apart p (args.classify h covered p hit) (args.exclusive h p owned)

#print axioms ValidateArgs.apart
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
