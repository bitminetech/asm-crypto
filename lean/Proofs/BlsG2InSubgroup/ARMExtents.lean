import Proofs.BlsClearCofactor.ARMExtents
import Proofs.BlsG2InSubgroup.ARMTables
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

theorem image_extent (base : Word) (i : Image) :
    (imageAt base i).base = (imageRegion base i).base ∧
    (imageAt base i).code.length ≤ (imageRegion base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl,Nat.le_refl _⟩
  | neg r => cases r <;> exact ⟨rfl,Nat.le_refl _⟩
  | add r =>
    have a := BlsClearCofactor.ARM64.image_extent
      (target base .add - BitVec.ofInt 64 (BlsClearCofactor.ARM64.delta .add)) (.add r)
    simp only [BlsClearCofactor.ARM64.imageAt,BlsClearCofactor.ARM64.Image.program,
      BlsClearCofactor.ARM64.imageRegion,BlsClearCofactor.ARM64.target,BitVec.sub_add_cancel] at a
    exact a
  | signed r =>
    have a := BlsClearCofactor.ARM64.image_extent
      (target base .signed - BitVec.ofInt 64 (BlsClearCofactor.ARM64.delta .signed)) (.signed r)
    simp only [BlsClearCofactor.ARM64.imageAt,BlsClearCofactor.ARM64.Image.program,
      BlsClearCofactor.ARM64.imageRegion,BlsClearCofactor.ARM64.target,BitVec.sub_add_cancel] at a
    exact a
  | psi i => exact BlsPsi.ARM64.code_extent (target base .psi) i
  | psi2 i => exact BlsPsi2.ARM64.code_extent (target base .psi2) i

end Crypto.BlsG2InSubgroup.ARM64
