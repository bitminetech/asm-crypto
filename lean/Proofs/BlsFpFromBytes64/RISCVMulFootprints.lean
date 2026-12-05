import Proofs.BlsFpFromBytes64.RISCVChildAccess

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFpMul.RISCV64 (Footprints resultRegion leftRegion rightRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside)

theorem mul_footprints {base : Addr} (c : Invocation base) {t u : CPU} {i : Stage}
    (fixed : Pointers c.cpu t) (call : Entered i base t u) (isMul : i.callee = .mul) :
    Footprints u := by
  obtain ⟨dst, left, right⟩ := child_pointers fixed call
  have spill : stackRegion u = childFrame c.cpu := child_stack_exact fixed call
  have a : leftRegion u = childLeft c.cpu i := by unfold leftRegion; rw [left]; cases i <;> rfl
  have b : rightRegion u = childRight base c.cpu i := by unfold rightRegion; rw [right]; cases i <;> rfl
  have d : resultRegion u = childOutput c.cpu i := by unfold resultRegion; rw [dst]; cases i <;> rfl
  have pool : constantRegion u = tableRegion base .mulModulus := by unfold constantRegion; rw [pool_address call isMul]; rfl
  refine ⟨spill.symm ▸ child_frame_valid c, d.symm ▸ child_output_valid c i,
    a.symm ▸ child_left_valid c i, b.symm ▸ child_right_valid c i, pool.symm ▸ c.tableValid .mulModulus,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spill, d]; exact child_frame_output c i
  · rw [spill, a]; exact child_frame_left c i
  · rw [spill, b]; exact child_frame_right c i
  · rw [spill, pool]; exact child_tables_separated c .mulModulus
  · apply Or.inr
    rw [d, a]
    cases i
    · intro p apart
      exact regionSlices_disjoint _ 80 48 176 48 c.stackValid (by decide) (by change _ ≤ 336; decide) p ⟨apart.2, apart.1⟩
    · exact regionSlices_disjoint _ 80 48 128 48 c.stackValid (by decide) (by change _ ≤ 336; decide)
    · cases isMul
  · apply Or.inr
    rw [d, b]
    cases i
    · intro p h
      exact c.stackTable .radixSquared p ⟨regionSlice_inside _ 176 48 c.stackValid (by change _ ≤ 336; decide) p h.1, h.2⟩
    · intro p h
      exact c.stackTable .radixCubed p ⟨regionSlice_inside _ 80 48 c.stackValid (by change _ ≤ 336; decide) p h.1, h.2⟩
    · cases isMul

end Crypto.BlsFpFromBytes64.RISCV64
