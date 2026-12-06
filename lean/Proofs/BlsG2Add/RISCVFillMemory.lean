import Proofs.BlsG2Add.RISCVFill

set_option autoImplicit false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem pairStores_outside (m : Memory) (dst : Addr) (words : Nat → Addr)
    (valid : (pointRegion dst).Valid) {p : Addr} (outside : ¬(pointRegion dst).Contains p)
    (n : Nat) (count : n ≤ 6) : (pairStores m dst words n).cells p = m.cells p := by
  have away (i : Nat) (fits : i+8 ≤ 288) : 8 ≤ (p-(dst+BitVec.ofNat 64 i)).toNat := by
    have room : i+8 ≤ (pointRegion dst).bytes := fits
    have localValid := slice_valid (pointRegion dst) i 8 valid room (by decide)
    exact caller_outside_delta _ localValid p fun h => outside (slice_inside _ _ _ valid room (by decide) p h)
  induction n with
  | zero => rfl
  | succ n ih =>
    change (((pairStores m dst words n).write64 (dst+BitVec.ofNat 64 (8*n)) (words n)).write64
      (dst+BitVec.ofNat 64 (8*n)+96#64) (words n)).cells p = _
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add,
      write64_cells_outside _ _ _ _ (away (8*n+96) (by omega)),
      write64_cells_outside _ _ _ _ (away (8*n) (by omega))]
    exact ih (by omega)

theorem pool_read_kept (s : CPU) (valid : (pointRegion (s.reg 15#5)).Valid)
    (poolValid : (Region.mk (s.reg 14#5) 48).Valid)
    (separate : (Region.mk (s.reg 14#5) 48).Disjoint (pointRegion (s.reg 15#5)))
    (i : Nat) (bound : i < 6) :
    (pairStores s.mem (s.reg 15#5) (constantsWords s) i).read64
      (s.reg 14#5+BitVec.ofNat 64 (8 * i)) = constantsWords s i := by
  unfold constantsWords wordAt
  apply read64_eq_of_cells
  intro j
  apply pairStores_outside _ _ _ valid _ i (by omega)
  intro hit
  have fit := j.isLt
  have inside := caller_region_contains_offset (Region.mk (s.reg 14#5) 48) poolValid (8 * i+j.val)
    (by change _ < 48; omega)
  exact separate _ ⟨by simpa only [Region.base, BitVec.ofNat_add, BitVec.add_assoc] using inside, hit⟩

end Crypto.BlsG2Add.RISCV64
