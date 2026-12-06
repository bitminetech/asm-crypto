import Proofs.Ed25519PublicKey.RISCV64CallerSHAWrapper

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)

private theorem saveDist (p a b c d : Addr) :
    p + a + b + c - (p + d) = a + b + c - d := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    p + a + b + c = (a + b + c) + p := by ac_rfl
    _ = ((a + b + c - d) + d) + p := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

set_option maxRecDepth 8192 in
theorem seedWrapper_savedFromGeometry (s : CPU) (seed : Vector UInt8 32) (data : SeedWrapperCallInputs s seed)
    (output : s.reg 11#5 = seedWrapperContext s + 496#64) (even : (s.reg 1#5).toNat % 2 = 0) :
    WrapperSaved s := by
  let ctx := seedWrapperContext s
  let init := seedWrapperInitEntry s
  let update := seedWrapperUpdateEntry s
  let final := seedWrapperFinalEntry s
  let entered := seedFinalizeEntered final
  have shape := seedWrapper_finalGeometry s data.init data.update data.updateSaved
  have updateView := wrapperUpdateEntry_view s data.init
  have initCtx : init.reg 10#5 = ctx :=
    (seedWrapperInit_effect (seedWrapperEntered s)).1.ctx.trans (enter_stack s 208)
  have updateFrame : savedBase update = ctx + (-112#64) := by
    change reservedStack update 0 = ctx + (-112#64)
    rw [← enter_stack update 0, show (execute (callerEnter 0) update).reg 2#5 = _ from updateView.sp, BitVec.sub_eq_add_neg]
  have finalFrame : savedBase final = ctx + (-112#64) := by
    rw [shape.saved, BitVec.sub_eq_add_neg]
  have compFrame : localBase entered = ctx + (-864#64) := by
    rw [shape.localStack, BitVec.sub_eq_add_neg]
  have saveBase : savedBase s = ctx + 208#64 := by
    unfold savedBase ctx seedWrapperContext reservedStack
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨even, ?_⟩
  intro i j
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have distance (off : Addr) :
      (p - (ctx + off)).toNat = (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - off).toNat := by
    change ((savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) - (ctx + off)).toNat = _
    rw [saveBase, saveDist]
  have bounds := (show ∀ (i : Fin 13) (j : Fin 8),
    72 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 0#64).toNat ∧
    104 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (-112#64)).toNat ∧
    8 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 64#64).toNat ∧
    32 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat ∧
    752 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - (-864#64)).toNat ∧
    128 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat ∧
    64 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 0#64).toNat ∧
    64 ≤ (208#64 + wordOffset i.val + BitVec.ofNat 64 j.val - 496#64).toNat by decide +kernel) i j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show init.reg 10#5 = _ from initCtx, ← BitVec.add_zero ctx, distance]
    exact bounds.1
  · rw [show savedBase update = _ from updateFrame, distance]
    exact bounds.2.1
  · rw [contextCount, show (seedUpdateEntered update).reg 10#5 = ctx from updateView.ctx, distance]
    exact bounds.2.2.1
  · rw [contextBuffer, show (seedUpdateEntered update).reg 10#5 = ctx from updateView.ctx, distance]
    exact bounds.2.2.2.1
  · rw [show savedBase final = _ from finalFrame, distance]
    exact bounds.2.1
  · rw [outsideFrame, show localBase entered = _ from compFrame, distance]
    exact bounds.2.2.2.2.1
  · rw [seedBuffer, show entered.reg 10#5 = ctx from shape.ctx, distance]
    exact bounds.2.2.2.2.2.1
  · rw [show entered.reg 10#5 = ctx from shape.ctx, ← BitVec.add_zero ctx, distance]
    exact bounds.2.2.2.2.2.2.1
  · rw [show entered.reg 11#5 = _ from shape.dest, show s.reg 11#5 = ctx + 496#64 from output, distance]
    exact bounds.2.2.2.2.2.2.2

end Crypto.Ed25519.PublicKey.RISCV64
