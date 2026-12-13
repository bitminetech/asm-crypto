import Proofs.Ed25519Verify.ARM64RootData
import Proofs.Ed25519Verify.ARM64AddPair
import Proofs.Ed25519Verify.ARM64EncodePair

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)
open Crypto.Ed25519.PointEncode (PointBytes)
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

theorem RootCursor.sameStack {base scope root s t i j}
    (a : RootCursor base scope root s i) (b : RootCursor base scope root t j) : s.sp = t.sp :=
  a.sp.trans b.sp.symm

theorem RootCursor.slotProtected {base scope root s off}
    (c : RootCursor base scope root s off) {n k : Nat} (fit : 1216 + n + k ≤ 1920)
    (q : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p)
    (p : BitVec 64) (h : (slot s n k).Contains p) : scope.protected p :=
  .inr (q p ((c.stack.slice (1216 + n) k fit).2.1 p (rootSlice c.sp n k ▸ h)))

theorem RootCursor.fieldStable {base scope root s out enter leave}
    (c : RootCursor base scope root s enter) (d : RootCursor base scope root out leave)
    (q : ∀ p, (localFrame root.sp).Contains p → scope.exclusive p)
    {offset : Nat} (fit : 1216 + offset + 32 ≤ 1920)
    (keep : ∀ p, scope.protected p → out.mem.cells p = s.mem.cells p) :
    fieldAt out (out.sp + BitVec.ofNat 64 offset) = fieldAt s (s.sp + BitVec.ofNat 64 offset) := by
  rw [d.sameStack c]
  apply field_eq_of_cells
  intro i
  let area := slot s offset 32
  have valid : (slot s offset 32).Valid := rootSlice c.sp offset 32 ▸ (c.stack.slice _ _ fit).1
  exact keep _ (c.slotProtected fit q _ (caller_region_contains_offset area valid i.val i.isLt))

private theorem forgetAddress (x : BitVec 64) (off atPC : Nat) (n : Nat)
    (far : n ≤ (BitVec.ofNat 64 atPC - BitVec.ofNat 64 off).toNat) :
    ¬(⟨x + BitVec.ofNat 64 off, n⟩ : Region).Contains (x + BitVec.ofNat 64 atPC) := by
  intro hit
  have diff : x + BitVec.ofNat 64 atPC - (x + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 atPC - BitVec.ofNat 64 off := by bv_omega
  change (x + BitVec.ofNat 64 off).toNat ≤ (x + BitVec.ofNat 64 atPC).toNat ∧
    (x + BitVec.ofNat 64 atPC).toNat < (x + BitVec.ofNat 64 off).toNat + n at hit
  have le : x + BitVec.ofNat 64 off ≤ x + BitVec.ofNat 64 atPC := BitVec.le_def.mpr hit.1
  rw [← diff, BitVec.toNat_sub_of_le le] at far
  omega

theorem RootCursor.returnInside {base scope root text}
    (q : PreludeInput base scope root text) (n : Nat) (fit : n < (verifyText base).bytes) :
    text.Contains (base + BitVec.ofNat 64 n) :=
  q.verifyTextContains _ (caller_region_contains_offset _ q.verifyTextValid n fit)

theorem AddReady.returnOutside {base scope root entry text} (q : PreludeInput base scope root text)
    (c : RootCursor base scope root entry 2416) (ready : AddReady base scope root entry)
    (a : entry.readReg64 .x0 = entry.sp + 128#64) (b : entry.readReg64 .x1 = entry.sp + 256#64)
    (dst : entry.readReg64 .x2 = entry.sp + 384#64) :
    ¬(Crypto.Ed25519.PointAdd.ARM64.borrow (addBase base) ready.call.cpu).protected
      (ready.call.cpu.readReg64 .lr) := by
  open Crypto.Ed25519.PointAdd.ARM64 in
  rw [ready.cpu, ready.link]
  have inText : text.Contains (base + 300#64) := RootCursor.returnInside q 300 (by change _ < 416; decide)
  have outside {n k : Nat} (fit : 1216 + n + k ≤ 1920) : ¬(slot entry n k).Contains (base + 300#64) :=
    fun hit => q.textApart _ ⟨(c.stack.slice _ _ fit).2.1 _ (rootSlice c.sp n k ▸ hit), inText⟩
  open Crypto.Ed25519.PointAdd.ARM64 in
  rintro ((w | ⟨op, h⟩ | l | r | coeff) | (stack | out))
  · exact forgetAddress base 2416 300 552 (by decide) w
  · cases op <;> first
    | exact forgetAddress base 4656 300 608 (by decide) (by simpa [addBase, childRegion, childBase, fieldOffset, mulOffset, BitVec.add_assoc, Crypto.Ed25519.FeMul.ARM64.imageRegion] using h)
    | exact forgetAddress base 5264 300 84 (by decide) (by simpa [addBase, childRegion, childBase, fieldOffset, addOffset, BitVec.add_assoc, Crypto.Ed25519.Add.ARM64.Standard.imageRegion] using h)
    | exact forgetAddress base 5360 300 84 (by decide) (by simpa [addBase, childRegion, childBase, fieldOffset, subOffset, BitVec.add_assoc, Crypto.Ed25519.Sub.ARM64.Standard.imageRegion] using h)
  · exact outside (n := 128) (k := 128) (by decide) (by simpa [inputRegion, slot, a] using l)
  · exact outside (n := 256) (k := 128) (by decide) (by simpa [rightRegion, slot, b] using r)
  · exact forgetAddress base 5512 300 32 (by decide)
      (by simpa [coefficientRegion, addBase, coefficientOffset, BitVec.add_assoc] using coeff)
  · exact q.textApart _ ⟨(c.stack.slice 480 736 (by decide)).2.1 _
      (childSlice c.sp (by decide : 736 ≤ 1216) ▸ stack), inText⟩
  · exact outside (n := 384) (k := 128) (by decide) (by simpa [outputRegion, slot, dst] using out)

theorem EncodeReady.returnOutside {base scope root entry text} (q : PreludeInput base scope root text)
    (c : RootCursor base scope root entry 3376) (ready : EncodeReady base scope root entry)
    (a : entry.readReg64 .x0 = entry.sp + 384#64) (dst : entry.readReg64 .x1 = entry.sp) :
    ¬(Crypto.Ed25519.PointEncode.ARM64.borrow (encodeBase base) ready.call.cpu).protected
      (ready.call.cpu.readReg64 .lr) := by
  open Crypto.Ed25519.PointEncode.ARM64 in
  rw [ready.cpu, ready.link]
  have inText : text.Contains (base + 312#64) := RootCursor.returnInside q 312 (by change _ < 416; decide)
  have outside {n k : Nat} (fit : 1216 + n + k ≤ 1920) : ¬(slot entry n k).Contains (base + 312#64) :=
    fun hit => q.textApart _ ⟨(c.stack.slice _ _ fit).2.1 _ (rootSlice c.sp n k ▸ hit), inText⟩
  open Crypto.Ed25519.PointEncode.ARM64 in
  rintro ((encode | power | multiply | freeze | exponent | source) | (stack | out))
  · exact forgetAddress base 3376 312 168 (by decide) encode
  · exact forgetAddress base 4320 312 200 (by decide)
      (by simpa [powerRegion, Crypto.Ed25519.FePow.ARM64.wrapperArea, encodeBase, powerOffset, BitVec.add_assoc] using power)
  · exact forgetAddress base 4656 312 608 (by decide)
      (by simpa [multiplyRegion, Crypto.Ed25519.FeMul.ARM64.imageRegion, encodeBase, multiplyOffset, BitVec.add_assoc] using multiply)
  · exact forgetAddress base 4528 312 124 (by decide)
      (by simpa [freezeRegion, Crypto.Ed25519.Freeze.ARM64.imageRegion, encodeBase, freezeOffset, BitVec.add_assoc] using freeze)
  · exact forgetAddress base 5448 312 32 (by decide)
      (by simpa [exponentRegion, encodeBase, exponentOffset, BitVec.add_assoc] using exponent)
  · exact outside (n := 384) (k := 128) (by decide) (by simpa [inputRegion, slot, a] using source)
  · exact q.textApart _ ⟨(c.stack.slice 768 448 (by decide)).2.1 _
      (childSlice c.sp (by decide : 448 ≤ 1216) ▸ stack), inText⟩
  · apply outside (n := 0) (k := 32) (by decide)
    simpa [outputRegion, slot, dst] using out

end Crypto.Ed25519.Verify.ARM64
