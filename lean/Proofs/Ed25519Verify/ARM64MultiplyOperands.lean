import Proofs.Ed25519Verify.ARM64MultiplyPair
import Proofs.Ed25519Verify.ARM64AcceptedMemory

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PointMul.ARM64 (inputScalar inputPoint outputPoint stackRegion doubleCode addCode wrapperRegion)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.Sign.ARM64.Multiply (ChildImages LinkedFootprint)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_valid disjoint_subsets)

structure MultiplyText (base : BitVec 64) (text : Region) (root : State) : Prop where
  images : ChildImages (multiplyBase base) (root.sp - 128#64) root.mem
  wrapper : ∀ p, (wrapperRegion (multiplyBase base)).Contains p → text.Contains p
  double : ∀ p, doubleCode (multiplyBase base) p → text.Contains p
  add : ∀ p, addCode (multiplyBase base) p → text.Contains p
  coefficient : ∀ p, (Crypto.Ed25519.PointAdd.ARM64.coefficientRegion
    (Crypto.Ed25519.PointMul.ARM64.addBase (multiplyBase base))).Contains p → text.Contains p

def MultiplyText.linked {base scope root text} (h : MultiplyText base text root)
    (q : PreludeInput base scope root text) : LinkedFootprint scope (multiplyBase base) :=
  ⟨fun p w => q.textOwned p (h.wrapper p w), fun p d => q.textOwned p (h.double p d),
   fun p a => q.textOwned p (h.add p a), fun p a => q.textOwned p (h.coefficient p a)⟩

theorem MultiplyText.current {base scope root entry text off} (h : MultiplyText base text root)
    (q : PreludeInput base scope root text) (c : RootCursor base scope root entry off) :
    ChildImages (multiplyBase base) (root.sp - 128#64) entry.mem := by
  let narrow : BorrowScope := ⟨text.Contains, fun _ => False⟩
  let footprint : LinkedFootprint narrow (multiplyBase base) :=
    ⟨fun p a => .inl (h.wrapper p a), fun p a => .inl (h.double p a),
     fun p a => .inl (h.add p a), fun p a => .inl (h.coefficient p a)⟩
  apply h.images.transfer footprint
  intro p hit
  have hText : text.Contains p := hit.elim id False.elim
  exact (c.externalCells p (q.textOwned p hText) (fun hFrame => q.textApart p ⟨hFrame, hText⟩)).symm

structure MultiplyOperand {base scope root entry off} (cur : RootCursor base scope root entry off)
    (area : Region) (dest : Nat) : Prop where
  valid : area.Valid
  protectedBytes : ∀ p, area.Contains p → scope.protected p
  read : ∀ p, area.Contains p → entry.mem.canRead p 1 = true
  scratchApart : (stackRegion entry).Disjoint area
  outputApart : (slot entry dest 128).Disjoint area

theorem RootRead.multiplyOperand {base scope root entry text off area dest}
    (read : RootRead scope root area) (q : PreludeInput base scope root text)
    (c : RootCursor base scope root entry off) (fit : 1216 + dest + 128 ≤ 1920) :
    MultiplyOperand c area dest := by
  have scratch : regionSlice (localFrame root.sp) 0 1216 = stackRegion entry :=
    childSlice c.sp (n := 1216) (by decide)
  exact ⟨read.valid, read.owns, read.current c,
    fun p h => read.outside p ⟨(c.stack.slice 0 1216 (by decide)).2.1 p (scratch ▸ h.1), h.2⟩,
    fun p h => read.outside p ⟨(c.stack.slice (1216 + dest) 128 fit).2.1 p (rootSlice c.sp dest 128 ▸ h.1), h.2⟩⟩

theorem RootCursor.stackMultiplyOperand {base scope root entry text off}
    (c : RootCursor base scope root entry off) (q : PreludeInput base scope root text)
    (n k dest : Nat) (srcFits : 1216 + n + k ≤ 1920) (dstFits : 1216 + dest + 128 ≤ 1920)
    (separate : n + k ≤ dest ∨ dest + 128 ≤ n) : MultiplyOperand c (slot entry n k) dest := by
  have sourceEq := rootSlice c.sp n k
  have destEq := rootSlice c.sp dest 128
  have scratch : regionSlice (localFrame root.sp) 0 1216 = stackRegion entry :=
    childSlice c.sp (n := 1216) (by decide)
  have grant := c.stack.slice (1216 + n) k srcFits
  have frame := stackRegion_valid root.sp 1920 c.stack.space
  refine ⟨sourceEq ▸ grant.1, c.slotProtected srcFits q.privateStack, sourceEq ▸ grant.2.2.1, ?_, ?_⟩
  · rw [← scratch, ← sourceEq]
    exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega)
  · rw [← destEq, ← sourceEq]
    rcases separate with liesBefore | liesAfter
    · intro p h
      exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega) p ⟨h.2, h.1⟩
    · exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega)

set_option maxRecDepth 12000 in
def operandsReady {base scope root entry text call}
    (q : PreludeInput base scope root text) (c : RootCursor base scope root entry 1968)
    (img : MultiplyText base text root)
    (scalar : MultiplyOperand c (inputScalar entry) call.destination)
    (point : MultiplyOperand c (inputPoint entry) call.destination)
    (formed : WellFormed (pointAt entry (inputPoint entry).base))
    (link : entry.readReg64 .lr = base + BitVec.ofNat 64 (stageSite call.stage + 4))
    (destination : entry.readReg64 .x2 = entry.sp + BitVec.ofNat 64 call.destination) :
    MultiplyReady call base scope root entry := by
  have fit : 1216 + call.destination + 128 ≤ 1920 := by cases call <;> decide
  have target : regionSlice (localFrame root.sp) (1216 + call.destination) 128 = outputPoint entry := by
    rw [rootSlice c.sp call.destination 128, slot, outputPoint, destination]
  have scratch : regionSlice (localFrame root.sp) 0 1216 = stackRegion entry :=
    childSlice c.sp (n := 1216) (by decide)
  have area : outputPoint entry = slot entry call.destination 128 := by
    simp [outputPoint, slot, destination]
  have grant := c.stack.slice _ _ fit
  have frame := stackRegion_valid root.sp 1920 c.stack.space
  let a : MultiplyOperands entry root.sp :=
    ⟨c.sp, c.stack, scalar.valid, scalar.read, scalar.scratchApart,
     point.valid, point.read, point.scratchApart, formed, target ▸ grant.1,
     fun p h => grant.2.1 p (target ▸ h),
     by rw [← scratch, ← target]; exact regionSlices_disjoint _ _ _ _ _ frame (by omega) (by change _ ≤ 1920; omega),
     area.symm ▸ point.outputApart, area.symm ▸ scalar.outputApart⟩
  exact multiplyReady c q a (img.current q c) (img.linked q) scalar.protectedBytes point.protectedBytes link destination

end Crypto.Ed25519.Verify.ARM64
