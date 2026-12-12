import Proofs.Ed25519Sign.ARM64RootResources

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice stackRegion_valid stackRegion_slice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt blockAt_same_cells)

set_option maxRecDepth 10000

abbrev workArea (root : Word) : Region := regionSlice (localFrame root) 0 1696
abbrev savedArea (root : Word) : Region := regionSlice (localFrame root) 1696 96

theorem stackSlot {root sp : Word} (depth : sp = root - 576#64) (offset width : Nat) :
    regionSlice (localFrame root) (1216 + offset) width =
      ⟨sp + BitVec.ofNat 64 offset, width⟩ := by
  have origin := stackRegion_slice root 1792 1216 576 (by decide)
  have start : (localFrame root).base + BitVec.ofNat 64 1216 = sp := by
    rw [depth]
    exact congrArg Region.base origin
  change (⟨(localFrame root).base + BitVec.ofNat 64 (1216 + offset), width⟩ : Region) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, start]

theorem cursorSlot {base scope initial s offset} (q : RootCursor base scope initial s offset)
    (position width : Nat) (fit : 1216 + position + width ≤ 1792) :
    let region : Region := ⟨s.sp + BitVec.ofNat 64 position, width⟩
    region.Valid ∧ ∀ p, region.Contains p → (localFrame initial.sp).Contains p := by
  have frame := stackRegion_valid initial.sp 1792 q.stack.space
  have location := stackSlot q.sp position width
  exact ⟨location ▸ regionSlice_valid _ _ _ frame fit,
    fun p hit => regionSlice_inside _ _ _ frame fit p (location ▸ hit)⟩

theorem workContains {root p : Word} (valid : 1792 ≤ root.toNat) (off size : Nat)
    (fit : off + size ≤ 1696) (hit : (regionSlice (localFrame root) off size).Contains p) :
    (workArea root).Contains p := by
  have frame := stackRegion_valid root 1792 valid
  have work := regionSlice_valid (localFrame root) 0 1696 frame (by change 0 + 1696 ≤ 1792; decide)
  have h := regionSlice_inside (workArea root) off size work fit p
  apply h
  simpa only [regionSlice, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit

theorem frameContainsWork {root p : Word} (valid : 1792 ≤ root.toNat)
    (hit : (workArea root).Contains p) : (localFrame root).Contains p :=
  regionSlice_inside _ 0 1696 (stackRegion_valid root 1792 valid) (by decide : 0 + 1696 ≤ 1792) p hit

theorem RootCursor.advance {profile base scope initial s out first last}
    (c : RootInput profile base scope initial) (q : RootCursor base scope initial s first)
    (pc : out.pc = base + BitVec.ofNat 64 last) (live : out.status = .Running)
    (stack : out.sp = s.sp) (args : SavedArgs out (initial.readReg64 .x1) (initial.readReg64 .x2) (base + 5912#64))
    (grants : HashStack initial.sp out.mem)
    (kept : ∀ p, scope.protected p → ¬(workArea initial.sp).Contains p → out.mem.cells p = s.mem.cells p) :
    RootCursor base scope initial out last := by
  refine ⟨pc, live, stack.trans q.sp, args, grants, ?_, ?_⟩
  · intro i
    refine (readSized_cells_eq _ _ _ .X64 false ?_).trans (q.saves i)
    intro j fits
    change j < 8 at fits
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have whole := stackRegion_valid initial.sp 1792 q.stack.space
    have slice := stackRegion_slice initial.sp 1792 1696 96 (by decide)
    have tail : (⟨initial.sp - 96#64, 96⟩ : Region).Valid :=
      slice ▸ regionSlice_valid (localFrame initial.sp) 1696 96 whole (by change 1696 + 96 ≤ 1792; decide)
    have h : (savedArea initial.sp).Contains (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j)) := by
      change (regionSlice (localFrame initial.sp) 1696 96).Contains _
      rw [show regionSlice (localFrame initial.sp) 1696 96 = ⟨initial.sp - 96#64, 96⟩ from slice]
      exact caller_region_contains_offset _ tail (8 * i.val + j)
        (by change 8 * i.val + j < 96; have := i.isLt; omega)
    have inside := regionSlice_inside (localFrame initial.sp) 1696 96 whole
      (by change 1696 + 96 ≤ 1792; decide) _ h
    exact kept _ (.inr (c.owned.stack _ inside)) (fun hit =>
      regionSlices_disjoint (localFrame initial.sp) 0 1696 1696 96 whole
        (by decide) (by change 1696 + 96 ≤ 1792; decide) _ ⟨hit, h⟩)
  · exact fun p owned other => (kept p owned (fun hit => other (frameContainsWork q.stack.space hit))).trans
      (q.untouched p owned other)

theorem holdBlock {base scope initial s offset} {out : State} {region : Region}
    (q : RootCursor base scope initial s offset)
    (frame : ∀ p, scope.protected p → ¬region.Contains p → out.mem.cells p = s.mem.cells p)
    (privateStack : ∀ p, (localFrame initial.sp).Contains p → scope.exclusive p)
    (position : Nat) (fit : 1216 + position + 32 ≤ 1792)
    (separate : (⟨s.sp + BitVec.ofNat 64 position, 32⟩ : Region).Disjoint region) :
    blockAt out.mem (s.sp + BitVec.ofNat 64 position) = blockAt s.mem (s.sp + BitVec.ofNat 64 position) := by
  apply blockAt_same_cells
  intro i
  have slice := cursorSlot q position 32 fit
  have hit := caller_region_contains_offset _ slice.1 i.val i.isLt
  exact frame _ (.inr (privateStack _ (slice.2 _ hit))) (fun other => separate _ ⟨hit, other⟩)

#print axioms RootCursor.advance
#print axioms holdBlock

end Crypto.Ed25519.Sign.ARM64
