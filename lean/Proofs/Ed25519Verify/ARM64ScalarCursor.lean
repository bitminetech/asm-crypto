import Proofs.Ed25519Verify.ARM64ScalarSchedule
import Proofs.Ed25519Verify.ARM64Prefix

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.BlsFp12Mul.ARM64 (view code_view)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open EthLib.Base.ByteOrder (ofLE)
open private verifyText_size from Proofs.Ed25519Verify.ARM64Prelude

def orderLiteral (base : BitVec 64) := base + 0x15e8#64

private def scalarBorrow (base sig : BitVec 64) : BorrowScope :=
  ⟨fun p => (verifyText base).Contains p ∨ (⟨sig + 32#64, 32⟩ : Region).Contains p ∨
      (⟨orderLiteral base, 32⟩ : Region).Contains p, fun _ => False⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2600000 in
theorem scalar_scheduled {base scope root before text}
    (q : PreludeInput base scope root text) (cur : RootCursor base scope root before 72)
    (sig : RootRead scope root ⟨root.readReg64 .x2 + 32#64, 32⟩)
    (order : RootRead scope root ⟨orderLiteral base, 32⟩)
    (orderValue : ofLE (fieldAt root (orderLiteral base)) = ScalarAdd.order)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    let small := decide (ofLE (signatureS root) < ScalarAdd.order)
    ∃ after, Schedule env tick ⟨before, fpcr⟩
      (scalarTrace (base + 72#64) before.sp (root.readReg64 .x2) small) ⟨after, fpcr⟩ ∧
      RootCursor base scope root after (if small then 112 else 376) ∧
      (∀ p, scope.protected p → after.mem.cells p = before.mem.cells p) := by
  let child := scalarBorrow base (root.readReg64 .x2)
  let clipped := view child before
  have sigBase : clipped.readReg64 .x21 = root.readReg64 .x2 := cur.registers.2.2.1
  have basePC : clipped.pc = base + 72#64 := cur.pc
  have constant : orderAddress clipped = orderLiteral base := by
    rw [orderAddress, basePC, BitVec.add_assoc]
    rfl
  have grants : ScalarReads clipped := by
    constructor
    · intro i
      rw [sigBase, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact view_region_read (scope := child) (s := before) (r := ⟨root.readReg64 .x2 + 32#64, 32⟩)
        sig.valid (fun p hit => .inl (.inr (.inl hit))) (sig.current cur) _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    · intro i
      rw [constant]
      exact view_region_read (scope := child) (s := before) (r := ⟨orderLiteral base, 32⟩)
        order.valid (fun p hit => .inl (.inr (.inr hit))) (order.current cur) _ _
        (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  have lit : ofLE (fieldAt clipped (orderAddress clipped)) = ScalarAdd.order := by
    rw [constant, view_field, order.field cur, orderValue]
  have scalar : fieldAt clipped (clipped.readReg64 .x21 + 32#64) = signatureS root := by
    rw [sigBase, view_field]
    exact sig.field cur
  have code : (program base).CodeLoaded clipped.mem := by
    apply code_view (cur.code q)
    intro i fit
    rw [verifyText_size] at fit
    exact .inl (.inl (caller_region_contains_offset _ q.verifyTextValid i fit))
  obtain ⟨trace, regs, platform⟩ := scalarGate_observation clipped grants lit
  rw [basePC, scalar, sigBase, show clipped.sp = before.sp from rfl] at trace
  obtain ⟨pc, _, sp, live⟩ := scalarGate_effect clipped grants lit
  have projected : (scalarGate clipped).pc =
      base + BitVec.ofNat 64 (if decide (ofLE (signatureS root) < ScalarAdd.order) then 112 else 376) := by
    rw [pc, scalar, basePC]
    by_cases inward : ofLE (signatureS root) < ScalarAdd.order
    · rw [if_pos inward, if_pos (by simpa only [decide_eq_true_eq] using inward), BitVec.add_assoc]
      rfl
    · rw [if_neg inward, if_neg (by simpa only [decide_eq_true_eq] using inward), BitVec.add_assoc]
      rfl
  have phase : LocalStage base child before (if decide (ofLE (signatureS root) < ScalarAdd.order) then 112 else 376)
      (scalarTrace (base + 72#64) before.sp (root.readReg64 .x2) (decide (ofLE (signatureS root) < ScalarAdd.order)))
      (scalarGate clipped) := by
    have same : NativeABIFields before clipped := ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨trace ▸ scalarGate_replay_exact basePC code cur.live grants lit, projected, live.trans cur.live, sp,
      regs, Crypto.Ed25519.PointEncode.ARM64.platformCompose same platform⟩
  have includes (p : Address) : child.protected p → scope.protected p := by
    rintro ((textHit | sigHit | orderHit) | impossible)
    · exact q.textOwned p (q.verifyTextContains p textHit)
    · exact sig.owns p sigHit
    · exact order.owns p orderHit
    · exact impossible.elim
  obtain ⟨out, run, next, _, _, keep⟩ :=
    schedule_stage cur q phase includes (fun _ h => h.elim) (fun _ h => h.elim) env tick fpcr
  exact ⟨out, run, next, fun p h => keep p h id⟩

end Crypto.Ed25519.Verify.ARM64
