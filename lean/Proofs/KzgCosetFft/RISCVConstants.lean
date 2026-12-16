import Proofs.KzgCosetFft.RISCVAccess
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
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
variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : Handoff base s u)

include h

theorem Handoff.mul_eq  : (ctx s u).mul = transformBase base Fft.Image.riscvMulDelta := by
  unfold Fft.RISCV64.Context.mul
  rw [(h.context ).1]
  rfl

theorem Handoff.add_eq  : (ctx s u).add = transformBase base Fft.Image.riscvAddDelta := by
  unfold Fft.RISCV64.Context.add
  rw [(h.context ).1]
  rfl

theorem Handoff.sub_eq  : (ctx s u).sub = transformBase base Fft.Image.riscvSubDelta := by
  unfold Fft.RISCV64.Context.sub
  rw [(h.context ).1]
  rfl

theorem Handoff.rev_eq  : Fft.RISCV64.revAt (ctx s u) = reversalBase base := by
  unfold Fft.RISCV64.revAt
  rw [(h.context ).1]
  exact rev_address base

theorem Handoff.stride_eq  : Fft.RISCV64.strideAt (ctx s u) = (strideRegion base).base := by
  unfold Fft.RISCV64.strideAt
  rw [(h.context ).1]
  exact stride_address base

theorem Handoff.pool_eq  : Fft.RISCV64.poolAt (ctx s u) = (poolText base).base := by
  unfold Fft.RISCV64.poolAt
  rw [h.mul_eq]
  rfl

include c
theorem Handoff.mul_const : Fft.RISCV64.Fixed (ctx s u) (Fft.RISCV64.mulRegion (ctx s u)) := by
  rw [Fft.RISCV64.mulRegion,h.mul_eq]
  exact h.constant c mul_listed

theorem Handoff.pool_const : Fft.RISCV64.Fixed (ctx s u) (Fft.RISCV64.pool (ctx s u)) := by
  rw [Fft.RISCV64.pool,h.pool_eq]
  exact h.constant c pool_listed

theorem Handoff.add_const : Fft.RISCV64.Fixed (ctx s u) (Fft.RISCV64.addRegion (ctx s u)) := by
  rw [Fft.RISCV64.addRegion,h.add_eq]
  exact h.constant c add_listed

theorem Handoff.sub_const : Fft.RISCV64.Fixed (ctx s u) (Fft.RISCV64.subRegion (ctx s u)) := by
  rw [Fft.RISCV64.subRegion,h.sub_eq]
  exact h.constant c sub_listed

theorem Handoff.stride_const : Fft.RISCV64.Fixed (ctx s u) (Fft.RISCV64.strideRegion (ctx s u)) := by
  rw [Fft.RISCV64.strideRegion,h.stride_eq]
  exact h.constant c stride_listed

theorem Handoff.stride_value : (Fft.RISCV64.view (ctx s u).entry).read64 (Fft.RISCV64.strideAt (ctx s u)) = 32#64 := by
  rw [h.stride_eq]
  exact (restricted_read64 _ _ _).trans ((h.literal c stride_listed rfl).trans c.reverseStride)

theorem Handoff.stride_read (p : Addr) (hit : (Fft.RISCV64.strideRegion (ctx s u)).Contains p) :
    (ctx s u).entry.mem.canRead p 1 = true := by
  apply h.can_read c p (.inl (.inr (.inr (.inl hit))))
  rw [Fft.RISCV64.strideRegion,h.stride_eq] at hit
  exact c.poolRead _ stride_listed p hit

theorem Handoff.pool_read (p : Addr) (hit : (Fft.RISCV64.pool (ctx s u)).Contains p) :
    (ctx s u).entry.mem.canRead p 1 = true := by
  apply h.can_read c p (.inl (.inr (.inr (.inr hit))))
  rw [Fft.RISCV64.pool,h.pool_eq] at hit
  exact c.poolRead _ pool_listed p hit

theorem Handoff.pool_cell (p : Addr) (hit : (poolText base).Contains p) :
    u.mem.cells p = s.mem.cells p :=
  h.fixed _ (.inr (.inr (.inr ⟨_,pool_listed,hit⟩)))

theorem Handoff.pool_word (i : Nat) (hi : i + 8 ≤ 40) :
    u.mem.read64 ((poolText base).base + BitVec.ofNat 64 i) =
      s.mem.read64 ((poolText base).base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.pool_cell c _ (caller_region_contains_offset _ (c.poolValid _ pool_listed) _
    (by change i + j.val < 40;have := j.isLt;omega))

theorem Handoff.pool_limbs :
    Crypto.P256.ModAdd.RISCV64.readLimbs (ctx s u).entry.mem (Fft.RISCV64.poolAt (ctx s u)) =
      Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (poolText base).base := by
  rw [h.pool_eq]
  have same := block_read_same _ (c.poolValid _ pool_listed) (by change 32 ≤ 40;decide) (h.pool_cell c)
  change Crypto.P256.ModAdd.RISCV64.readLimbs (restrictMem (fftScope s u) u.mem) _ =
    Crypto.P256.ModAdd.RISCV64.readLimbs s.mem _
  rw [← same]
  simp only [Crypto.P256.ModAdd.RISCV64.readLimbs,restricted_read64]

theorem Handoff.inverse_word :
    (ctx s u).entry.mem.read64 (Fft.RISCV64.poolAt (ctx s u) + 32#64) =
      s.mem.read64 ((poolText base).base + 32#64) := by
  rw [h.pool_eq]
  exact (restricted_read64 _ _ _).trans (h.pool_word c 32 (by decide))

end Crypto.Kzg.CosetFft.RISCV64
