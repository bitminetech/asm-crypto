import Proofs.BlsG2InSubgroup.ARMExtents
import Proofs.BlsG2InSubgroup.ARMResources
import Proofs.BlsPsi.ARMEqual
import Proofs.BlsPsi2.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2InSubgroup.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsG2InSubgroupImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped
  code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

theorem scope_view (base : Word) (sc : BorrowScope) (s : Arm64.State) :
    scopeAt base (view sc s) = scopeAt base s := rfl

noncomputable def clipped {base : Word} (c : Resources base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine { c with
    cpu := view sc c.cpu
    code := ?_
    reads := ?_
    readStack := fun p h => restrict_byte_read (.inr (.inl h)) (c.readStack p h)
    pools := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.pools p h)
    writes := fun p h => restrict_byte_write h (c.writes p h)
    tables := c.tables.change (fun p _ => Crypto.BlsFp6Mul.RISCV64.restricted_read8 sc c.cpu.mem p)
    canonical := by
      simpa only [Canonical,loc,view_sp,view_reg,readFp2,view_mem,readWords,restricted_read64] using c.canonical
    permissions := ?_ }
  · intro i
    apply code_view (c.code i)
    intro j hj
    refine .inl (.inl ⟨i,?_⟩)
    change (imageRegion base i).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
    rw [(image_extent base i).1]
    exact caller_region_contains_offset _ (c.codeValid i) j (Nat.lt_of_lt_of_le hj (image_extent base i).2)
  · intro i p hit
    apply restrict_byte_read _ (c.reads i p hit)
    by_cases hi : i = .input
    · subst i;exact .inl (.inr (.inr hit))
    · exact .inr (.inl (c.inStack i hi p hit))
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

#print axioms clipped
end Crypto.BlsG2InSubgroup.ARM64
