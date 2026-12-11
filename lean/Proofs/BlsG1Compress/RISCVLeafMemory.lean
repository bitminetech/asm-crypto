import Proofs.BlsG1Compress.RISCVAffineMemory
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside frame_base_end stackRegion_slice)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

/-- Both leaf paths load the same linked modulus and Montgomery inverse as G1 affine. -/
theorem toBytes_pool (base : Addr) : Crypto.BlsFpToBytes.RISCV64.StandardCall.constantsRegion (Callee.toBytes.base base) =
    modulusArea base := by
  simp only [Crypto.BlsFpToBytes.RISCV64.StandardCall.constantsRegion, Crypto.BlsFpToBytes.RISCV64.StandardCall.canonicalBase,
    Crypto.BlsFpCanonical.RISCV64.StandardCall.constantRegion, Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase,
    Callee.base, Callee.delta, modulusArea, inverseAddress, Crypto.BlsG1Affine.RISCV64.inverseAt,
    Crypto.BlsFpInverse.RISCV64.Standard.poolArea, Crypto.BlsFpInverse.RISCV64.Standard.powAt,
    Crypto.BlsFpPow.RISCV64.Standard.poolArea, Crypto.BlsFpPow.RISCV64.Standard.calleeBase, BitVec.add_assoc]
  congr 1

theorem signBit_pool (base : Addr) : Crypto.BlsFpSignBit.RISCV64.StandardCall.childConstantsRegion (Callee.signBit.base base) =
    modulusArea base := by
  simp only [Crypto.BlsFpSignBit.RISCV64.StandardCall.childConstantsRegion, Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase,
    Crypto.BlsFpCanonical.RISCV64.StandardCall.constantRegion, Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase,
    Callee.base, Callee.delta, modulusArea, inverseAddress, Crypto.BlsG1Affine.RISCV64.inverseAt,
    Crypto.BlsFpInverse.RISCV64.Standard.poolArea, Crypto.BlsFpInverse.RISCV64.Standard.powAt,
    Crypto.BlsFpPow.RISCV64.Standard.poolArea, Crypto.BlsFpPow.RISCV64.Standard.calleeBase, BitVec.add_assoc]
  congr 1

def leafStack (s : CPU) : Region := regionSlice (frame s) 976 400

theorem leaf_stack {base : Addr} {origin s : CPU} {offset : Nat} (cursor : Cursor base origin s offset) :
    (⟨s.reg 2#5 - 400#64, 400⟩ : Region) = leafStack origin := by
  rw [leafStack, frame, stackRegion_slice _ _ _ _ (by decide), cursor.stack, BitVec.sub_sub]
  rfl

theorem leaf_stack_inside {base : Addr} (c : Invocation base) (p : Addr) (hit : (leafStack c.cpu).Contains p) :
    (frame c.cpu).Contains p :=
  regionSlice_inside _ 976 400 (frame_valid c) (by change 976 + 400 ≤ 1600; decide) p hit

theorem leaf_stack_size {base : Addr} (c : Invocation base) {s : CPU} {offset : Nat}
    (cursor : Cursor base c.cpu s offset) : 400 ≤ (s.reg 2#5).toNat ∧ (s.reg 2#5).toNat % 16 = 0 := by
  have reserved := c.stackAvailable
  have aligned := c.alignedStack
  have ends : (s.reg 2#5).toNat + 224 = (c.cpu.reg 2#5).toNat := by
    rw [cursor.stack]
    exact frame_base_end _ 224 (by omega)
  omega

theorem leaf_return_aligned {base : Addr} (c : Invocation base) (child : Callee) :
    (child.resume base).toNat % 2 = 0 := by
  have even : base.toNat % 2 = 0 := c.codeAligned .wrapper
  rw [Callee.resume, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even]
  cases child <;> decide

theorem read_limbs_view (grants : BorrowScope) (s : CPU) (p : Addr) :
    readLimbs (restrictMem grants s.mem) p = readLimbs s.mem p := by
  simp only [readLimbs, restricted_read64]

theorem affine_x_canonical (p : Crypto.BlsG1Neg.Point) (valid : Crypto.BlsG1Neg.Valid p) :
    (Crypto.BlsG1Affine.reference p).1 < Crypto.BlsFpNeg.modulus := by
  rw [← Crypto.BlsG1Affine.plan_eq_reference p valid]
  exact Crypto.BlsG1Affine.multiply_reduced _ _

theorem affine_y_canonical (p : Crypto.BlsG1Neg.Point) (valid : Crypto.BlsG1Neg.Valid p) :
    (Crypto.BlsG1Affine.reference p).2 < Crypto.BlsFpNeg.modulus := by
  rw [← Crypto.BlsG1Affine.plan_eq_reference p valid]
  exact Crypto.BlsG1Affine.multiply_reduced _ _

end Crypto.BlsG1Compress.RISCV64
