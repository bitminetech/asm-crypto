import Proofs.Ed25519Verify.ARM64AcceptedMemory

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)

theorem RootCursor.fieldStableOutside {base scope root s out enter leave}
    (c : RootCursor base scope root s enter) (d : RootCursor base scope root out leave)
    (q : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p)
    {offset written width : Nat} (fit : 1216 + offset + 32 ≤ 1920) (writeFit : 1216 + written + width ≤ 1920)
    (keep : ∀ p, scope.protected p → ¬(slot s written width).Contains p → out.mem.cells p = s.mem.cells p)
    (apart : offset + 32 ≤ written ∨ written + width ≤ offset) :
    fieldAt out (out.sp + BitVec.ofNat 64 offset) = fieldAt s (s.sp + BitVec.ofNat 64 offset) := by
  rw [d.sameStack c]
  apply field_eq_of_cells
  intro i
  let addr := s.sp + BitVec.ofNat 64 offset + BitVec.ofNat 64 i.val
  have left : (slot s offset 32).Valid := rootSlice c.sp offset 32 ▸ (c.stack.slice _ _ fit).1
  have hit : (slot s offset 32).Contains addr := caller_region_contains_offset _ left i.val i.isLt
  apply keep addr (c.slotProtected fit q addr hit)
  intro overlap
  have inside : (regionSlice (localFrame root.sp) (1216 + offset) 32).Contains addr := by
    rw [rootSlice c.sp offset 32]
    exact hit
  have write : (regionSlice (localFrame root.sp) (1216 + written) width).Contains addr := by
    rw [rootSlice c.sp written width]
    exact overlap
  have frame := stackRegion_valid root.sp 1920 c.stack.space
  rcases apart with before | after
  · exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega) addr ⟨inside, write⟩
  · exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega) addr ⟨write, inside⟩

end Crypto.Ed25519.Verify.ARM64
