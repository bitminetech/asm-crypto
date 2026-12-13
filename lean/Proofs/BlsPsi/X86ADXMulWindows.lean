import Proofs.BlsPsi.X86ADXMulDispatch

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)

structure MulWindows {base : Val} (c : Invocation base) (y : Bool) : Prop where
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
  stackLink : (multiplyStack c.cpu).Disjoint (callSlot c.cpu)
  targetRight : (workCoordinate c.cpu y).Disjoint (temporary c.cpu)
  targetLink : (workCoordinate c.cpu y).Disjoint (callSlot c.cpu)

theorem mul_windows {base : Val} (c : Invocation base) (y : Bool) : MulWindows c y := by
  have mRoom : (if y then 96 else 0)+96 ≤ (multipliersArea base).bytes := by change (if y then 96 else 0)+96 ≤ 192; cases y <;> decide
  have rRoom : 192+96 ≤ (scratch c.cpu).bytes := by change 192+96 ≤ 288; decide
  have tRoom : (if y then 96 else 0)+96 ≤ (scratch c.cpu).bytes := by change (if y then 96 else 0)+96 ≤ 288; cases y <;> decide
  have sRoom : 1200+312 ≤ (frame c.cpu).bytes := by change 1200+312 ≤ 1864; decide
  have full : 1520+288 ≤ (frame c.cpu).bytes := by change 1520+288 ≤ 1864; decide
  have stackAway : (multiplyStack c.cpu).Disjoint (scratch c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) full
  have targetWork := regionSlice_inside _ _ _ (scratch_valid c) tRoom
  have rightWork := regionSlice_inside _ _ _ (scratch_valid c) rRoom
  exact ⟨regionSlice_valid _ _ _ c.multipliersValid mRoom,
    regionSlice_valid _ _ _ (scratch_valid c) rRoom,
    regionSlice_valid _ _ _ (scratch_valid c) tRoom,
    regionSlice_valid _ _ _ (frame_valid c) sRoom,
    regionSlice_inside _ _ _ c.multipliersValid mRoom,
    fun p h => work_inside c (rightWork p h),
    fun p h => work_inside c (targetWork p h),
    regionSlice_inside _ _ _ (frame_valid c) sRoom,
    fun p h => stackAway p ⟨h.1,rightWork p h.2⟩,
    fun p h => stackAway p ⟨h.1,targetWork p h.2⟩,
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1512+8 ≤ 1864; decide),
    regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by cases y <;> decide) rRoom,
    fun p h => callSlot_temporary c p ⟨h.2,targetWork p h.1⟩⟩

theorem aligned_call_slot {base : Val} (c : Invocation base) :
    (callSlot c.cpu).base.toNat % 16 = 8 := by
  have available := c.stackAvailable
  have exactEnd := frame_base_end (c.cpu.regs.get .rsp) 352 (by change 1864 ≤ _ at available; omega)
  change (c.cpu.regs.get .rsp-352#64).toNat+352 = (c.cpu.regs.get .rsp).toNat at exactEnd
  have shape : (callSlot c.cpu).base = c.cpu.regs.get .rsp-352#64 := by rw [callSlot_start]; bv_omega
  rw [shape]
  have aligned := c.stackAligned
  omega

theorem source_stack_aligned {base : Val} (c : Invocation base) (k : Nat)
    (multiple : k % 8 = 0) (bound : k < 2^64) :
    ((scratch c.cpu).base + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have available := c.stackAvailable
  have exactEnd := frame_base_end (c.cpu.regs.get .rsp) 344 (by change 1864 ≤ _ at available; omega)
  change (c.cpu.regs.get .rsp-344#64).toNat+344 = (c.cpu.regs.get .rsp).toNat at exactEnd
  rw [scratch_shape]
  change ((c.cpu.regs.get .rsp-344#64)+BitVec.ofNat 64 k).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  have aligned := c.stackAligned
  omega

end Crypto.BlsPsi.X86_64.ADX
