import Proofs.Ed25519Verify.X86ChildFrame
import Proofs.Ed25519Verify.X86MulAdmission
import Proofs.Ed25519Verify.X86Prefix

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (Encoding PointBytes WellFormed)
open Crypto.Ed25519.PointMul.X86_64 (scalarAt scalarRegion inputRegion outputRegion)
open Native (Replay)

theorem EntryInput.mulBasePoint {profile base scope root s seen}
    (c : EntryInput profile base scope root) (cursor : Cursor base root scope seen s Stage.baseMul.start) :
    pointAt (Stage.baseMul.entry s) (basePointRegion base).base = Crypto.Ed25519.PublicKey.basePointBytes := by
  obtain ⟨first, _⟩ := c.dispatch .baseMul cursor.replay cursor.regs.stack cursor.pc cursor.live
    (c.multiplyTarget .basePoint)
  have run := cursor.replay.append first
  have stable : KeepsSlice root (Stage.baseMul.entry s) (basePointRegion base) :=
    fun p h => run.frame p (c.frameInput.separate p (c.basePointOwned p h))
  exact (stable.point c.basePointValid rfl).trans c.basePointBytes

theorem EntryInput.mulInputFrame {profile base scope root s seen} (c : EntryInput profile base scope root)
    (slot : MultiplySlot) (cursor : Cursor base root scope seen s slot.stage.start)
    (off len : Nat) (start : 1176 ≤ off) (bound : off+len ≤ 1840) :
    KeepsSlice s (slot.stage.entry s) (regionSlice (frame root) off len) :=
  fun p h => c.childFrame slot.stage cursor rfl (c.multiplyTarget slot) p
    (fun hi => regionSlices_disjoint _ 1168 8 off len c.frameValid start bound p ⟨hi, h⟩)

theorem EntryInput.mulKeyPoint {profile base scope root s seen}
    (c : EntryInput profile base scope root) (cursor : Cursor base root scope seen s Stage.keyMul.start) :
    pointAt (Stage.keyMul.entry s) (s.regs.get .rsp) = pointAt s (s.regs.get .rsp) := by
  have area := cursor.regs.regionAt 0 128
  have loc : (regionSlice (frame root) 1176 128).base = s.regs.get .rsp := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using congrArg Region.base area
  rw [← loc]
  exact (c.mulInputFrame .publicKey cursor 1176 128 (by decide) (by decide)).point
    (regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 1840; decide)) rfl

theorem EntryInput.mulScalar {profile base scope root s seen}
    (c : EntryInput profile base scope root) (slot : MultiplySlot)
    (cursor : Cursor base root scope seen s slot.stage.start) :
    fieldAt (slot.stage.entry s) (slot.scalar s).base =
      (match slot with | .basePoint => signatureS root | .publicKey => fieldAt s (s.regs.get .rsp + 448#64)) := by
  cases slot with
  | basePoint =>
    obtain ⟨path, call⟩ := c.dispatch .baseMul cursor.replay cursor.regs.stack cursor.pc cursor.live
      (c.multiplyTarget .basePoint)
    have ran := cursor.replay.append path
    let area := regionSlice (signatureRegion root) 32 32
    have loc : area.base = root.regs.get .rdx + 32#64 := rfl
    have valid : area.Valid := regionSlice_valid _ 32 32 c.signatureValid (by change _ ≤ 64; decide)
    have stable : KeepsSlice root (Stage.baseMul.entry s) area := fun p h =>
      ran.frame p (c.frameInput.separate p (c.signatureOwned p
        (Crypto.HMACSHA256.regionSlice_inside _ _ _ c.signatureValid (by change _ ≤ 64; decide) p h)))
    change fieldAt (Stage.baseMul.entry s) (s.regs.get .r12 + 32#64) =
      fieldAt root (root.regs.get .rdx + 32#64)
    rw [cursor.regs.signature, ← loc]
    exact stable.field valid rfl
  | publicKey =>
    have area : (regionSlice (frame root) 1624 32).base = s.regs.get .rsp + 448#64 :=
      congrArg Region.base (cursor.regs.regionAt 448 32)
    change fieldAt (Stage.keyMul.entry s) (s.regs.get .rsp + 448#64) =
      fieldAt s (s.regs.get .rsp + 448#64)
    rw [← area]
    exact (c.mulInputFrame .publicKey cursor 1624 32 (by decide) (by decide)).field
      (regionSlice_valid _ _ _ c.frameValid (by change _ ≤ 1840; decide)) rfl

theorem scalarAt_fieldAt (s : Cpu) (p : Val) : scalarAt s p = fieldAt s p := by
  apply Vector.ext
  intro i fit
  simp only [scalarAt, Vector.getElem_ofFn, ← field_byte s p ⟨i, fit⟩]

def mulResultPoint (slot : MultiplySlot) (out : Cpu) : PointBytes :=
  pointAt out (out.regs.get .rsp + BitVec.ofNat 64 slot.dest)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
attribute [local irreducible] fieldAt pointAt PointMul.Result scalarAt in
theorem MultiplyCompleted.math {slot base scope root s t out physical}
    {r : MultiplyStage slot base scope root s t physical} (done : MultiplyCompleted r out) :
    PointMul.Result (fieldAt t (slot.scalar s).base) (pointAt t (slot.source base s).base)
      (mulResultPoint slot out) r.formed := by
  obtain ⟨_, _, scalar, point, destination⟩ := multiplyRegions r.call r.outerSP
  have eq : (regionSlice (X86_64.frame root) (1176+slot.dest) 128).base =
      out.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
    rw [done.stack, r.outerSP]
    change root.regs.get .rsp - 1840#64 + BitVec.ofNat 64 (1176 + slot.dest) =
      root.regs.get .rsp - 664#64 + BitVec.ofNat 64 slot.dest
    rw [BitVec.ofNat_add]
    bv_omega
  have h := done.result.result
  change PointMul.Result (scalarAt t (scalarRegion t).base) (pointAt t (inputRegion t).base)
    (pointAt out (outputRegion t).base) _ at h
  unfold mulResultPoint
  have input : pointAt t (inputRegion t).base = pointAt t (slot.source base s).base :=
    congrArg (fun region => pointAt t region.base) point
  have output : pointAt out (outputRegion t).base = pointAt out (out.regs.get .rsp + BitVec.ofNat 64 slot.dest) :=
    congrArg (fun a => pointAt out a) ((congrArg Region.base destination).trans eq)
  have scalarEq : scalarAt t (scalarRegion t).base = fieldAt t (slot.scalar s).base :=
    (scalarAt_fieldAt _ _).trans (congrArg (fun region => fieldAt t region.base) scalar)
  have transport (i₁ i₂ o₁ o₂ : PointBytes) (s₁ s₂ : Encoding)
      (iv₁ : WellFormed i₁) (iv₂ : WellFormed i₂)
      (hi : i₁ = i₂) (ho : o₁ = o₂) (hs : s₁ = s₂) :
      PointMul.Result s₁ i₁ o₁ iv₁ → PointMul.Result s₂ i₂ o₂ iv₂ := by
    subst i₂; subst o₂; subst s₂; exact id
  exact transport _ _ _ _ _ _ _ _ input output scalarEq h

end Crypto.Ed25519.Verify.X86_64
