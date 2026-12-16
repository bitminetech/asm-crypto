import Proofs.KzgInterpolate.X86Access
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.Interpolate.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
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
variable {profile : Profile} {base : Val} {s u : Cpu} (c : Invocation profile base s) (h : Handoff profile base s u)

include h

theorem Handoff.mul_eq {auth : Authority} : (ctx profile u auth).mul = transformBase profile base Fft.Image.x86MulDelta := by
  unfold Fft.X86_64.Context.mul
  rw [(h.context (auth := auth)).1]
  cases profile <;> rfl

theorem Handoff.add_eq {auth : Authority} : (ctx profile u auth).add = transformBase profile base Fft.Image.x86AddDelta := by
  unfold Fft.X86_64.Context.add
  rw [(h.context (auth := auth)).1]
  cases profile <;> rfl

theorem Handoff.sub_eq {auth : Authority} : (ctx profile u auth).sub = transformBase profile base Fft.Image.x86SubDelta := by
  unfold Fft.X86_64.Context.sub
  rw [(h.context (auth := auth)).1]
  cases profile <;> rfl

theorem Handoff.rev_eq {auth : Authority} : Fft.X86_64.revAt (ctx profile u auth) = reversalBase profile base := by
  unfold Fft.X86_64.revAt
  rw [(h.context (auth := auth)).1]
  exact rev_address profile base

theorem Handoff.stride_eq {auth : Authority} : Fft.X86_64.strideAt (ctx profile u auth) = (strideRegion profile base).base := by
  unfold Fft.X86_64.strideAt
  rw [(h.context (auth := auth)).1]
  exact stride_address profile base

theorem Handoff.pool_eq {auth : Authority} : Fft.X86_64.poolAt (ctx profile u auth) = (poolText profile base).base := by
  unfold Fft.X86_64.poolAt
  rw [h.mul_eq]
  rfl

include c
theorem Handoff.mul_const : Fft.X86_64.Fixed (ctx profile u c.authority) (Fft.X86_64.mulRegion (ctx profile u c.authority)) := by
  rw [Fft.X86_64.mulRegion,h.mul_eq]
  exact h.constant c mul_listed

theorem Handoff.pool_const : Fft.X86_64.Fixed (ctx profile u c.authority) (Fft.X86_64.pool (ctx profile u c.authority)) := by
  rw [Fft.X86_64.pool,h.pool_eq]
  exact h.constant c pool_listed

theorem Handoff.add_const : Fft.X86_64.Fixed (ctx profile u c.authority) (Fft.X86_64.addRegion (ctx profile u c.authority)) := by
  rw [Fft.X86_64.addRegion,h.add_eq]
  exact h.constant c add_listed

theorem Handoff.sub_const : Fft.X86_64.Fixed (ctx profile u c.authority) (Fft.X86_64.subRegion (ctx profile u c.authority)) := by
  rw [Fft.X86_64.subRegion,h.sub_eq]
  exact h.constant c sub_listed

theorem Handoff.stride_const : Fft.X86_64.Fixed (ctx profile u c.authority) (Fft.X86_64.strideRegion (ctx profile u c.authority)) := by
  rw [Fft.X86_64.strideRegion,h.stride_eq]
  exact h.constant c stride_listed

theorem Handoff.stride_value : (Fft.X86_64.view (ctx profile u c.authority).entry).read64 (Fft.X86_64.strideAt (ctx profile u c.authority)) = 32#64 := by
  rw [h.stride_eq]
  exact (h.literal c stride_listed rfl).trans (by rw [← byteView_read64];exact c.reverseStride)

theorem Handoff.stride_read (p : Val) (hit : (Fft.X86_64.strideRegion (ctx profile u c.authority)).Contains p) :
    canonical p = true ∧ (ctx profile u c.authority).auth.readable p := by
  apply h.can_read c p (.inl (.inr (.inr (.inl hit))))

theorem Handoff.pool_read (p : Val) (hit : (Fft.X86_64.pool (ctx profile u c.authority)).Contains p) :
    canonical p = true ∧ (ctx profile u c.authority).auth.readable p := by
  apply h.can_read c p (.inl (.inr (.inr (.inr (.inl hit)))))

theorem Handoff.pool_cell (p : Val) (hit : (poolText profile base).Contains p) :
    (byteView u.mem).cells p = (byteView s.mem).cells p :=
  Crypto.Kzg.FrPow.X86_64.same_cell_of_read (h.fixed _ pool_listed p hit)

theorem Handoff.pool_word (i : Nat) (hi : i + 8 ≤ 40) :
    (byteView u.mem).read64 ((poolText profile base).base + BitVec.ofNat 64 i) =
      (byteView s.mem).read64 ((poolText profile base).base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.pool_cell c _ (caller_region_contains_offset _ (c.fixedValid _ pool_listed) _
    (by change i + j.val < 40;have := j.isLt;omega))

open Crypto.Kzg.FrMul.X86_64 (correctionConstants constantWord)
theorem Handoff.constant_word (i : Nat) (hi : i + 8 ≤ 40) :
    constantWord u (ctx profile u c.authority).mul i = constantWord s (transformBase profile base Fft.Image.x86MulDelta) i := by
  rw [h.mul_eq,constantWord,constantWord,byteView_read64,byteView_read64,BitVec.ofNat_add,
    ← BitVec.add_assoc]
  exact h.pool_word c i hi

theorem Handoff.correction :
    correctionConstants u (ctx profile u c.authority).mul = correctionConstants s (transformBase profile base Fft.Image.x86MulDelta) := by
  unfold correctionConstants
  rw [h.constant_word c 0 (by decide),h.constant_word c 8 (by decide),
    h.constant_word c 16 (by decide),h.constant_word c 24 (by decide)]

end Crypto.Kzg.Interpolate.X86_64
