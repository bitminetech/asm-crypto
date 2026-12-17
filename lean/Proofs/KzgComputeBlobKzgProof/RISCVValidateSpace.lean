import Proofs.KzgValidateG1.RISCVEqual
import Proofs.KzgComputeBlobKzgProof.RISCVValidateLaunch
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s u : CPU} {n : Nat}

theorem rom_listed {r : Region} (hit : rom r) : Fixed rom base s r :=
  .inr (.inr (.inr (.inr (.inr hit))))

namespace ValidateArgs
variable (args : ValidateArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.KzgValidateG1.RISCV64.fullStack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 2880).Contains p → _
  rw [args.stack]
  exact stack_child (used := 112) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.KzgValidateG1.RISCV64.fullStack u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 2880).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 112) h.enough (by decide)

theorem input_area : Crypto.BlsKeyValidatePoint.RISCV64.callerInput u = (buffers s n).encoded := by
  unfold Crypto.BlsKeyValidatePoint.RISCV64.callerInput
  rw [args.input]
  rfl

theorem output_area : Crypto.KzgValidateG1.RISCV64.output u = (buffers s n).point := by
  unfold Crypto.KzgValidateG1.RISCV64.output
  unfold Crypto.BlsKeyValidatePoint.RISCV64.callerOutput
  rw [args.point]
  rfl

variable {c : Invocation rom base s n} (h : AtCall c u)
include h

theorem point_inside : ∀ p, (Crypto.KzgValidateG1.RISCV64.output u).Contains p → (buffers s n).scratch.Contains p := by
  rw [args.output_area]
  exact h.ready.point_inside

theorem stack_point : (Crypto.KzgValidateG1.RISCV64.fullStack u).Disjoint (Crypto.KzgValidateG1.RISCV64.output u) :=
  Crypto.HMACSHA256.disjoint_subsets c.mapping.stackStorage (args.inside h.parent) (args.point_inside h)

theorem exclusive (p : Address) :
    (Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u).exclusive p → (scope rom base s n).exclusive p := by
  rintro (st | out)
  · exact .inl (args.inside h.parent p st)
  · exact .inr (.inl (args.point_inside h p out))

theorem key_shared (p : Address) (hit : (Crypto.BlsKeyValidatePoint.RISCV64.callerInput u).Contains p) :
    (scope rom base s n).shared p :=
  .inr (.inr (.inl (args.input_area ▸ hit)))

end ValidateArgs

/-- Immutable validation code and constants, excluding the dynamic input. -/
def ValidateText (base p : Addr) : Prop :=
  ∃ u : CPU, (Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u).shared p ∧ ¬(Crypto.BlsKeyValidatePoint.RISCV64.callerInput u).Contains p

def CoversValidate (rom : Region → Prop) (base : Addr) :=
  ∀ p, ValidateText base p → ∃ r, rom r ∧ r.Contains p

variable {c : Invocation rom base s n} (h : AtCall c u) (args : ValidateArgs base s u n)
    (covered : CoversValidate rom base)
include h args covered

theorem ValidateArgs.classify (p : Address) (hit : (Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u).shared p) :
    (scope rom base s n).shared p := by
  by_cases key : (Crypto.BlsKeyValidatePoint.RISCV64.callerInput u).Contains p
  · exact args.key_shared h p key
  obtain ⟨r,fixed,mem⟩ := covered p ⟨u,hit,key⟩
  exact .inr (.inr (.inr ⟨r,rom_listed fixed,mem⟩))

theorem ValidateArgs.delegate :
    Delegated (scope rom base s n) (Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u) :=
  ⟨fun p hit => .inl (args.classify h covered p hit),args.exclusive h⟩

theorem ValidateArgs.apart (p : Address) (owned : (Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u).exclusive p) :
    ¬(Crypto.KzgValidateG1.RISCV64.scopeAt (validateBase base) u).shared p :=
  fun hit => c.mapping.apart p (args.classify h covered p hit) (args.exclusive h p owned)

#print axioms ValidateArgs.apart
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
