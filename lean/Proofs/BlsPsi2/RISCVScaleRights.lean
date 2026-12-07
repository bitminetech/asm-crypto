import Proofs.BlsPsi2.RISCVScaleGeometry

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Memory Width)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_read restricted_write)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem narrow_read_window {r : Region} {m : Crypto.RISCV64.Memory} {borrow : BorrowScope} (valid : r.Valid)
    (inside : ∀ p, r.Contains p → borrow.protected p)
    (read : Crypto.BlsFp2MulFp.RISCV64.ReadWindow r m) :
    Crypto.BlsFp2MulFp.RISCV64.ReadWindow r (restrictMem borrow m) := by
  intro off alignment fits
  have held (i : Nat) (hi : i < 8) : borrow.protected (r.base+BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside _ (caller_region_contains_offset _ valid _ (by omega))
  simp only [Access.permitted,Width.bytes]
  rw [restricted_read held]
  exact read off alignment fits

theorem narrow_write_window {r : Region} {m : Crypto.RISCV64.Memory} {borrow : BorrowScope} (valid : r.Valid)
    (inside : ∀ p, r.Contains p → borrow.exclusive p)
    (write : Crypto.BlsFp2MulFp.RISCV64.WriteWindow r m) :
    Crypto.BlsFp2MulFp.RISCV64.WriteWindow r (restrictMem borrow m) := by
  intro off alignment fits
  have held (i : Nat) (hi : i < 8) : borrow.exclusive (r.base+BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside _ (caller_region_contains_offset _ valid _ (by omega))
  simp only [Access.permitted,Width.bytes]
  rw [restricted_write held]
  exact write off alignment fits

structure ScaleWindows {base : Addr} (c : Invocation base) : Prop where
  resultValid : (temporary (pointArea c.cpu).base).Valid
  sourceValid : (affineArea (scratch c.cpu).base 0).Valid
  resultAligned : (temporary (pointArea c.cpu).base).base.toNat % 8 = 0
  sourceAligned : (affineArea (scratch c.cpu).base 0).base.toNat % 8 = 0
  frameAligned : (scaleFrame c.cpu).base.toNat % 8 = 0
  sourceInside : ∀ p, (affineArea (scratch c.cpu).base 0).Contains p → (scratch c.cpu).Contains p
  resultInside : ∀ p, (temporary (pointArea c.cpu).base).Contains p → (pointArea c.cpu).Contains p

theorem scale_windows {base : Addr} (c : Invocation base) : ScaleWindows c := by
  let xy := scratch_window c
  have scratch_eq : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
  have point_eq : stateArea (pointArea c.cpu).base = pointArea c.cpu := rfl
  have xyValid : (xyArea (scratch c.cpu).base).Valid := scratch_eq.symm ▸ xy.extent
  have ptValid : (stateArea (pointArea c.cpu).base).Valid := point_eq.symm ▸ c.point.extent
  refine ⟨coordinate_valid ptValid 2,affine_valid xyValid 0,?_,?_,?_,?_,?_⟩
  · change (((pointArea c.cpu).base)+192#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    have align := c.point.aligned
    change ((pointArea c.cpu).base.toNat + 192) % 8 = 0
    omega
  · change ((scratch c.cpu).base+0#64).toNat % 8 = 0
    rw [BitVec.add_zero]
    exact xy.aligned
  · have endFrame := frame_base_end (c.cpu.reg 2) 1952 c.stackAvailable
    have old := c.stackAligned
    change ((c.cpu.reg 2 - 1952#64) + 1456#64).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((c.cpu.reg 2 - 1952#64).toNat + 1456) % 8 = 0
    change (c.cpu.reg 2 - 1952#64).toNat + 1952 = (c.cpu.reg 2).toNat at endFrame
    omega
  · intro p h
    exact scratch_eq ▸ affine_inside xyValid 0 p h
  · intro p h
    exact point_eq ▸ coordinate_inside ptValid 2 p h

end Crypto.BlsPsi2.RISCV64
