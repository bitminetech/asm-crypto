import Proofs.Ed25519Verify.ARM64PairedProgress
import Proofs.Ed25519Verify.ARM64Prefix
import Proofs.Ed25519Verify.ARM64AcceptedMemory

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)
set_option maxRecDepth 14000

theorem StagePair.prefix {base text scopeL scopeR rootL rootR s t limit}
    {ctx : PairedContext base text scopeL scopeR rootL rootR} (p : StagePair ctx s t 112 limit)
    (sigL : RootRead scopeL rootL ⟨rootL.readReg64 .x2, 32⟩)
    (sigR : RootRead scopeR rootR ⟨rootR.readReg64 .x2, 32⟩) :
    ∃ u v, Nonempty (StagePair ctx u v 144 (limit + 8)) ∧ PrefixCopied rootL u ∧ PrefixCopied rootR v ∧
      (∀ n, n + 32 ≤ 128 →
        fieldAt u (u.sp + BitVec.ofNat 64 n) = fieldAt s (s.sp + BitVec.ofNat 64 n)) ∧
      (∀ n, n + 32 ≤ 128 →
        fieldAt v (v.sp + BitVec.ofNat 64 n) = fieldAt t (t.sp + BitVec.ofNat 64 n)) := by
  obtain ⟨u, left, uc, dataL, keepL⟩ :=
    prefix_scheduled ctx.left p.cursorL sigL ctx.envL p.nextLeft ctx.fpcrL
  obtain ⟨v, right, vc, dataR, keepR⟩ :=
    prefix_scheduled ctx.right p.cursorR sigR ctx.envR p.nextRight ctx.fpcrR
  rw [← p.sameSP, ← ctx.agreement.signature, ← ctx.agreement.key] at right
  have count : (prefixTrace base s.sp (rootL.readReg64 .x2) (rootL.readReg64 .x0)).length ≤ 8 := by
    rfl
  have preserved {scope : BorrowScope} {root before after : State}
      (a : PreludeInput base scope root text) (c : RootCursor base scope root before 112)
      (d : RootCursor base scope root after 144)
      (keep : ∀ p, scope.protected p → ¬(⟨before.sp + 448#64, 64⟩ : Region).Contains p →
        after.mem.cells p = before.mem.cells p) (n : Nat) (hn : n + 32 ≤ 128) :
      fieldAt after (after.sp + BitVec.ofNat 64 n) = fieldAt before (before.sp + BitVec.ofNat 64 n) := by
    rw [d.sameStack c]
    apply Crypto.Ed25519.FePow.ARM64.field_eq_of_cells
    intro i
    have slotFit : 1216 + n + 32 ≤ 1920 := by omega
    have valid : (slot before n 32).Valid := rootSlice c.sp n 32 ▸ (c.stack.slice _ _ slotFit).1
    have hit := caller_region_contains_offset (slot before n 32) valid i.val i.isLt
    apply keep _ (c.slotProtected slotFit a.privateStack _ hit)
    intro written
    have together := regionSlices_disjoint (localFrame root.sp) (1216 + n) 32 1664 64
      (stackRegion_valid root.sp 1920 c.stack.space) (by omega) (by change _ ≤ 1920; decide)
    let addr := (slot before n 32).base + BitVec.ofNat 64 i.val
    have left : (regionSlice (localFrame root.sp) (1216 + n) 32).Contains addr := by
      rw [rootSlice c.sp n 32]
      exact hit
    have right : (regionSlice (localFrame root.sp) 1664 64).Contains addr := by
      rw [rootSlice c.sp 448 64]
      exact written
    exact together addr ⟨left, right⟩
  exact ⟨u, v, ⟨p.append left right uc vc count⟩, dataL, dataR,
    preserved ctx.left p.cursorL uc keepL, preserved ctx.right p.cursorR vc keepR⟩

end Crypto.Ed25519.Verify.ARM64
