import Proofs.BlsPsi.RISCVMulGeometry

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)

structure MulWindows {base : Addr} (c : Invocation base) (y : Bool) : Prop where
  left : (multiplierSlice base y).Valid
  right : (temporary c.cpu).Valid
  target : (workCoordinate c.cpu y).Valid
  stack : (multiplyStack c.cpu).Valid
  leftIn : ∀ p, (multiplierSlice base y).Contains p → (multipliersArea base).Contains p
  rightIn : ∀ p, (temporary c.cpu).Contains p → (frame c.cpu).Contains p
  targetIn : ∀ p, (workCoordinate c.cpu y).Contains p → (frame c.cpu).Contains p
  stackIn : ∀ p, (multiplyStack c.cpu).Contains p → (frame c.cpu).Contains p
  stackRight : (multiplyStack c.cpu).Disjoint (temporary c.cpu)
  stackTarget : (multiplyStack c.cpu).Disjoint (workCoordinate c.cpu y)
  targetRight : (workCoordinate c.cpu y).Disjoint (temporary c.cpu)
  leftAligned : (multiplierSlice base y).base.toNat % 8 = 0
  rightAligned : (temporary c.cpu).base.toNat % 8 = 0
  targetAligned : (workCoordinate c.cpu y).base.toNat % 8 = 0
  stackAligned : (multiplyStack c.cpu).base.toNat % 8 = 0
  spAligned : (c.cpu.reg 2-400#64).toNat % 16 = 0

theorem mul_windows {base : Addr} (c : Invocation base) (y : Bool) : MulWindows c y := by
  have ml : (if y then 96 else 0)+96 ≤ 192 := by cases y <;> decide
  have tRoom : (1648 + if y then 96 else 0)+96 ≤ 2048 := by cases y <;> decide
  have rRoom : 1840+96 ≤ 2048 := by decide
  have sRoom : 1264+384 ≤ 2048 := by decide
  refine ⟨regionSlice_valid _ _ _ c.multipliersInput.extent ml,
    regionSlice_valid _ _ _ (frame_valid c) rRoom,
    regionSlice_valid _ _ _ (frame_valid c) tRoom,
    regionSlice_valid _ _ _ (frame_valid c) sRoom,
    regionSlice_inside _ _ _ c.multipliersInput.extent ml,
    regionSlice_inside _ _ _ (frame_valid c) rRoom,
    regionSlice_inside _ _ _ (frame_valid c) tRoom,
    regionSlice_inside _ _ _ (frame_valid c) sRoom,
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) rRoom,
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by cases y <;> decide) tRoom,
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by cases y <;> decide) rRoom,
    ?_,?_,?_,?_,?_⟩
  · change ((multipliersArea base).base+BitVec.ofNat 64 (if y then 96 else 0)).toNat % 8 = 0
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    have align := c.multipliersInput.aligned
    cases y
    · change ((multipliersArea base).base.toNat+0) % 8 = 0
      omega
    · change ((multipliersArea base).base.toNat+96) % 8 = 0
      omega
  · exact slice_aligned c 1840 (by decide) (by decide)
  · exact slice_aligned c (1648 + if y then 96 else 0) (by cases y <;> decide) (by cases y <;> decide)
  · exact slice_aligned c 1264 (by decide) (by decide)
  · have ends := frame_base_end (c.cpu.reg 2) 400 (by have h := c.stackAvailable; change 2048 ≤ _ at h; omega)
    change (c.cpu.reg 2-400#64).toNat+400 = (c.cpu.reg 2).toNat at ends
    have aligned := c.stackAligned
    omega

end Crypto.BlsPsi.RISCV64
