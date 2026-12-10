import Proofs.BlsFpSqrt.RISCVStandardSquareEntry
import Proofs.BlsFpMul.RISCVStandardInvocation
import Proofs.BlsFpPow.RISCVProductResult

namespace Crypto.BlsFpSqrt.RISCV64.Standard

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute Replay loaded CodeGrants fragment_replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs poolAddress)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints leftRegion rightRegion resultRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack savedMemory read_outside_stack)


def productStack (s : CPU) : Region := regionSlice (frame s) 928 80

theorem square_regions {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    let q := squareEntry base s
    stackRegion q = productStack c.cpu ∧ resultRegion q = squareArea c.cpu ∧
      leftRegion q = candidateArea c.cpu ∧ rightRegion q = candidateArea c.cpu ∧ constantRegion q = poolArea base := by
  have entry := square_entry p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stackRegion savedStack
    change Region.mk ((squareEntry base s).reg 2#5 - 80#64) 80 = productStack c.cpu
    rw [entry.stack]
    change Region.mk (c.cpu.reg 2#5 - 208#64 - 80#64) 80 =
      Region.mk (c.cpu.reg 2#5 - 1216#64 + 928#64) 80
    congr 1
    bv_omega
  · unfold resultRegion
    change Region.mk ((squareEntry base s).reg 12#5) 48 = _
    rw [entry.result]
    rfl
  · unfold leftRegion
    change Region.mk ((squareEntry base s).reg 10#5) 48 = _
    rw [entry.left]
    rfl
  · unfold rightRegion
    change Region.mk ((squareEntry base s).reg 11#5) 48 = _
    rw [entry.right]
    rfl
  · unfold constantRegion Crypto.BlsFpMul.RISCV64.StandardCall.poolAddress
    rw [entry.pc]
    rfl

theorem footprints {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    Footprints (squareEntry base s) := by
  obtain ⟨scratch, target, left, right, constants⟩ := square_regions p
  have work := regionSlice_valid (frame c.cpu) 928 80 c.frame_valid (by change 928 + 80 ≤ 1216; decide)
  have result := regionSlice_valid (frame c.cpu) 1056 48 c.frame_valid (by change 1056 + 48 ≤ 1216; decide)
  have input := regionSlice_valid (frame c.cpu) 1008 48 c.frame_valid (by change 1008 + 48 ≤ 1216; decide)
  have workResult : (productStack c.cpu).Disjoint (squareArea c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 1056 + 48 ≤ 1216; decide)
  have workInput : (productStack c.cpu).Disjoint (candidateArea c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 1008 + 48 ≤ 1216; decide)
  have resultInput : (squareArea c.cpu).Disjoint (candidateArea c.cpu) :=
    fun x h => regionSlices_disjoint (frame c.cpu) 1008 48 1056 48 c.frame_valid
      (by decide) (by change 1056 + 48 ≤ 1216; decide) x ⟨h.2, h.1⟩
  have apart : (productStack c.cpu).Disjoint (poolArea base) := by
    intro x h
    have inside := regionSlice_inside _ _ _ c.frame_valid (by change 928 + 80 ≤ 1216; decide) x h.1
    exact c.separated x (.inr inside) (.inr (.inr (.inr (.inl h.2))))
  exact ⟨scratch ▸ work, target ▸ result, left ▸ input, right ▸ input, constants ▸ c.pool.extent,
    scratch ▸ target ▸ workResult, scratch ▸ left ▸ workInput, scratch ▸ right ▸ workInput,
    scratch ▸ constants ▸ apart, target ▸ left ▸ resultInput, target ▸ right ▸ resultInput⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
