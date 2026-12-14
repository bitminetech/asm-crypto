import Proofs.BlsFp12Frobenius.ARMMultiply

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def work (s : Arm64.State) : Region := slice (stack s) 384 96

theorem work_base (s : Arm64.State) : (work s).base = scratch s := by
  change s.sp - 576#64 + 384#64 = s.sp - 192#64
  bv_omega

theorem child_allocated {initial curr : Arm64.State} (sp : curr.sp = scratch initial) :
    BlsFp2MulStandard.ARM64.stackRegion curr = child initial := by
  change (⟨curr.sp - 384#64, 384⟩ : Region) = ⟨initial.sp - 576#64 + 0#64, 384⟩
  rw [sp, scratch, BitVec.add_zero]
  congr 1
  bv_omega

theorem work_region (s : Arm64.State) : work s = fp2Region (scratch s) := by
  change (⟨(work s).base, 96⟩ : Region) = ⟨scratch s, 96⟩
  rw [work_base]

theorem child_valid {base : Word} (c : Invocation base) : (child c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 576; decide) (by decide)

theorem work_valid {base : Word} (c : Invocation base) : (work c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 576; decide) (by decide)

theorem child_inside {base : Word} (c : Invocation base) (p : Word) :
    (child c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 576; decide) (by decide) p

theorem work_inside {base : Word} (c : Invocation base) (p : Word) :
    (work c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 576; decide) (by decide) p

theorem child_work {base : Word} (c : Invocation base) : (child c.cpu).Disjoint (work c.cpu) :=
  slices_disjoint _ 0 384 384 96 c.stackValid (by decide) (by change _ ≤ 576; decide) (by decide) (by decide)

theorem child_spill {base : Word} (c : Invocation base) : (child c.cpu).Disjoint (spill c.cpu) :=
  slices_disjoint _ 0 384 480 96 c.stackValid (by decide) (by change _ ≤ 576; decide) (by decide) (by decide)

theorem work_spill {base : Word} (c : Invocation base) : (work c.cpu).Disjoint (spill c.cpu) :=
  slices_disjoint _ 384 96 480 96 c.stackValid (by decide) (by change _ ≤ 576; decide) (by decide) (by decide)

theorem powers_valid {base : Word} (c : Invocation base) (i : Fin 6) :
    (fp2Region (laneAddr (powers base).base i)).Valid :=
  lane_valid (show (whole (powers base).base).Valid from c.tablesValid .powers) i

theorem powers_inside {base : Word} (c : Invocation base) (i : Fin 6) (p : Word) :
    (fp2Region (laneAddr (powers base).base i)).Contains p → (powers base).Contains p :=
  lane_inside (show (whole (powers base).base).Valid from c.tablesValid .powers) _ _

theorem lane_aligned {p : Word} (aligned : p.toNat % 8 = 0) (i : Fin 6) :
    (laneAddr p i).toNat % 8 = 0 := by
  rw [laneAddr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), BitVec.toNat_ofNat,
    Nat.add_mod _ _ 8, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
  have multiple : (96 * i.val) % 8 = 0 := by omega
  simp [multiple]

end Crypto.BlsFp12Frobenius.ARM64
