import Proofs.KzgCosetFft.ARMAccess
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.Kzg.FrSub (modulusWords modulus)
open Crypto.Kzg.FrMul (negInverse)
variable {base : Word} {s u : State} (c : Invocation base s) (h : Handoff base s u)

include h

theorem Handoff.mul_eq  : (ctx base s u).mul = transformBase base Fft.Image.arm64MulDelta := by
  unfold Fft.ARM64.Context.mul
  rw [(h.context ).1]
  rfl

theorem Handoff.add_eq  : (ctx base s u).add = transformBase base Fft.Image.arm64AddDelta := by
  unfold Fft.ARM64.Context.add
  rw [(h.context ).1]
  rfl

theorem Handoff.sub_eq  : (ctx base s u).sub = transformBase base Fft.Image.arm64SubDelta := by
  unfold Fft.ARM64.Context.sub
  rw [(h.context ).1]
  rfl

theorem Handoff.rev_eq  : Fft.ARM64.revAt (ctx base s u) = reversalBase base := by
  unfold Fft.ARM64.revAt
  rw [(h.context ).1]
  exact rev_address base

theorem Handoff.stride_eq  : Fft.ARM64.strideAt (ctx base s u) = (strideRegion base).base := by
  unfold Fft.ARM64.strideAt
  rw [(h.context ).1]
  exact stride_address base

theorem Handoff.pool_eq  : Fft.ARM64.poolAt (ctx base s u) = (poolText base).base := by
  unfold Fft.ARM64.poolAt
  rw [h.mul_eq]
  rfl

include c
theorem Handoff.mul_const : Fft.ARM64.Fixed (ctx base s u) (Fft.ARM64.mulRegion (ctx base s u)) := by
  rw [Fft.ARM64.mulRegion,h.mul_eq]
  exact h.constant c mul_listed

theorem Handoff.pool_const : Fft.ARM64.Fixed (ctx base s u) (Fft.ARM64.pool (ctx base s u)) := by
  rw [Fft.ARM64.pool,h.pool_eq]
  exact h.constant c pool_listed

theorem Handoff.add_const : Fft.ARM64.Fixed (ctx base s u) (Fft.ARM64.addRegion (ctx base s u)) := by
  rw [Fft.ARM64.addRegion,h.add_eq]
  exact h.constant c add_listed

theorem Handoff.sub_const : Fft.ARM64.Fixed (ctx base s u) (Fft.ARM64.subRegion (ctx base s u)) := by
  rw [Fft.ARM64.subRegion,h.sub_eq]
  exact h.constant c sub_listed

theorem Handoff.stride_const : Fft.ARM64.Fixed (ctx base s u) (Fft.ARM64.strideRegion (ctx base s u)) := by
  rw [Fft.ARM64.strideRegion,h.stride_eq]
  exact h.constant c stride_listed

theorem Handoff.stride_value : (Fft.ARM64.view (ctx base s u).entry).read64 (Fft.ARM64.strideAt (ctx base s u)) = 32#64 := by
  rw [h.stride_eq]
  exact (restricted_read64 _ _ _).trans ((h.literal c stride_listed rfl).trans c.reversalStride)

theorem Handoff.stride_read (p : Word) (hit : (Fft.ARM64.strideRegion (ctx base s u)).Contains p) :
    (ctx base s u).entry.mem.canRead p 1 = true := by
  apply h.can_read c p (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))
  rw [Fft.ARM64.strideRegion,h.stride_eq] at hit
  exact c.fixedRead _ stride_listed p hit

theorem Handoff.pool_read (p : Word) (hit : (Fft.ARM64.pool (ctx base s u)).Contains p) :
    (ctx base s u).entry.mem.canRead p 1 = true := by
  apply h.can_read c p (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr hit))))))))
  rw [Fft.ARM64.pool,h.pool_eq] at hit
  exact c.fixedRead _ pool_listed p hit

theorem Handoff.pool_cell (p : Word) (hit : (poolText base).Contains p) :
    u.mem.cells p = s.mem.cells p :=
  h.fixed _ pool_listed p hit

theorem Handoff.pool_word (i : Nat) (hi : i + 8 ≤ 40) :
    u.mem.read64 ((poolText base).base + BitVec.ofNat 64 i) =
      s.mem.read64 ((poolText base).base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.pool_cell c _ (caller_region_contains_offset _ (c.fixedValid _ pool_listed) _
    (by change i + j.val < 40;have := j.isLt;omega))

theorem Handoff.pool_limbs :
    Crypto.P256.ModAdd.ARM64.readLimbs (ctx base s u).entry.mem (Fft.ARM64.poolAt (ctx base s u)) =
      Crypto.P256.ModAdd.ARM64.readLimbs s.mem (poolText base).base := by
  rw [h.pool_eq]
  have same := block_read_same _ (c.fixedValid _ pool_listed) (by change 32 ≤ 40;decide) (h.pool_cell c)
  change Crypto.P256.ModAdd.RISCV64.readLimbs (restrictMem (fftScope base s u) u.mem) _ =
    Crypto.P256.ModAdd.RISCV64.readLimbs s.mem _
  rw [← same]
  simp only [Crypto.P256.ModAdd.RISCV64.readLimbs,restricted_read64]

theorem Handoff.inverse_word :
    (ctx base s u).entry.mem.read64 (Fft.ARM64.poolAt (ctx base s u) + 32#64) =
      s.mem.read64 ((poolText base).base + 32#64) := by
  rw [h.pool_eq]
  exact (restricted_read64 _ _ _).trans (h.pool_word c 32 (by decide))

end Crypto.Kzg.CosetFft.ARM64
