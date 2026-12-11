import Proofs.Ed25519PointEncode.ARM64FieldValue

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (fieldRegion)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

private theorem stackHeld {base : Word} (c : Invocation base) {p : Word}
    (h : (stackRegion c.cpu).Contains p) : (borrow base c.cpu).protected p := .inr (.inl h)

private theorem inputHeld {base : Word} (c : Invocation base) {p : Word}
    (h : (inputRegion c.cpu).Contains p) : (borrow base c.cpu).protected p :=
  .inl (.inr (.inr (.inr (.inr (.inr h)))))

theorem mulWrites {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (pre : FieldTail c s (multiplyStage x)) (p : Word) :
    (Crypto.Ed25519.FeMul.ARM64.mulScope (multiplyRegion base).base (childMultiply x pre).cpu).exclusive p ↔
      (slice (stackRegion c.cpu) (freezeSourceOffset x) 32).Contains p ∨
      (slice (stackRegion c.cpu) 192 64).Contains p := by
  change (fieldRegion (Crypto.Ed25519.FeMul.ARM64.resultAddr ((multiplyStage x).enter s))).Contains p ∨
    (Crypto.Ed25519.FeMul.ARM64.scratchRegion ((multiplyStage x).enter s)).Contains p ↔ _
  rw [mulResult x pre, mulScratch x pre]

theorem freezeWrites {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (pre : FieldTail c s (freezeStage x)) (p : Word) :
    (Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope (freezeRegion base).base (childFreeze x pre).cpu).exclusive p ↔
      (slice (stackRegion c.cpu) (freezeDestinationOffset x) 32).Contains p := by
  change (fieldRegion (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr ((freezeStage x).enter s))).Contains p ↔ _
  rw [freezeCallDestination x pre]

private theorem readLocal {base : Word} {s t : State} (c : Invocation base) (slot : Nat)
    (valid : slot + 32 ≤ 448) (preserve : ∀ p, (slice (stackRegion c.cpu) slot 32).Contains p →
      s.mem.cells p = t.mem.cells p) :
    fieldAt s (localAddr c.cpu slot) = fieldAt t (localAddr c.cpu slot) :=
  heldField (slice_valid c.stackValid valid (by decide)) rfl preserve

private theorem readPointCoordinates {base : Word} {s : State} (c : Invocation base) (x : Bool)
    (p : ∀ a, (inputRegion c.cpu).Contains a → s.mem.cells a = c.cpu.mem.cells a) :
    fieldAt s (slice (inputRegion c.cpu) (coordinateOffset x) 32).base =
      coordinate (pointAt c.cpu) (if x then 0 else 1) := by
  have fits : coordinateOffset x + 32 ≤ 128 := by cases x <;> decide
  have keep : fieldAt s (slice (inputRegion c.cpu) (coordinateOffset x) 32).base =
      fieldAt c.cpu (slice (inputRegion c.cpu) (coordinateOffset x) 32).base :=
    heldField (slice_valid c.inputFits fits (by decide)) rfl
      (fun a h => p a (slice_inside c.inputFits fits (by decide) a h))
  rw [keep, coordinateAt]
  cases x <;> rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem fieldSeriesPacked {base : Word} {c : Invocation base} {s : State} (pre : FieldTail c s .multiplyX)
    (inverse : fieldAt s (localAddr c.cpu 256) =
      Crypto.Ed25519.FePow.foldedReference (coordinate (pointAt c.cpu) 2) inverseExponent)
    (point : ∀ p, (inputRegion c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p)
    (tick : Nat) :
    ∃ out seen, NativePath base (stationary (borrow base c.cpu)) tick s seen out ∧ seen.length ≤ 380 ∧
      EncoderTail c out 112 ∧ out.readReg64 .x0 = 0#64 ∧
      (setSignBit (encodeXLimb out) (encodeYLimb out)).bytes = (reference (pointAt c.cpu)).2 ∧
      SameCellsOn (saveRegion c.cpu).Contains out.mem s.mem ∧
      ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨mx, ex, ax, nx, rx, preY, ownX, frameX⟩ := multiplyStep true pre tick
  obtain ⟨my, ey, ay, ny, ry, preFx, ownY, frameY⟩ := multiplyStep false preY (tick + ex.length)
  obtain ⟨fx, efx, afx, nfx, rfx, _, preFy, ownFx, frameFx⟩ :=
    freezeStep true preFx (tick + (ex ++ ey).length)
  obtain ⟨fy, efy, afy, nfy, rfy, _, post, ownFy, frameFy⟩ :=
    freezeStep false preFy (tick + ((ex ++ ey) ++ efx).length)
  have left := multiplyValueInLocals true pre rx
  have right := multiplyValueInLocals false preY ry
  have keptPoint (p : Word) (hp : (inputRegion c.cpu).Contains p) :
      mx.mem.cells p = c.cpu.mem.cells p := by
    apply (frameX p (inputHeld c hp) ?_).trans (point p hp)
    intro writes
    have allowed := (multiplyScope true pre).exclusiveInside p writes
    rcases allowed with stack | out
    · exact c.stackShared p stack (.inr (.inr (.inr (.inr (.inr hp)))))
    · exact c.outputShared p out (.inr (.inr (.inr (.inr (.inr hp)))))
  have keptInverse : fieldAt mx (localAddr c.cpu 256) = fieldAt s (localAddr c.cpu 256) := by
    apply readLocal c 256 (by decide)
    intro p hp
    apply frameX p (stackHeld c (slice_inside c.stackValid (by decide : 256 + 32 ≤ 448) (by decide) p hp))
    rw [mulWrites true pre]
    intro ex
    rcases ex with output | scratch
    · exact disjointSlices c.stackValid (by decide : 256 + 32 ≤ 448) (by decide : 288 + 32 ≤ 448)
        (by decide) (by decide) (by decide) p ⟨hp, output⟩
    · exact disjointSlices c.stackValid (by decide : 192 + 64 ≤ 448) (by decide : 256 + 32 ≤ 448)
        (by decide) (by decide) (by decide) p ⟨scratch, hp⟩
  have keptX : fieldAt my (localAddr c.cpu 288) = fieldAt mx (localAddr c.cpu 288) := by
    apply readLocal c 288 (by decide)
    intro p hp
    apply frameY p (stackHeld c (slice_inside c.stackValid (by decide : 288 + 32 ≤ 448) (by decide) p hp))
    rw [mulWrites false preY]
    intro ex
    rcases ex with output | scratch
    · exact disjointSlices c.stackValid (by decide : 288 + 32 ≤ 448) (by decide : 320 + 32 ≤ 448)
        (by decide) (by decide) (by decide) p ⟨hp, output⟩
    · exact disjointSlices c.stackValid (by decide : 192 + 64 ≤ 448) (by decide : 288 + 32 ≤ 448)
        (by decide) (by decide) (by decide) p ⟨scratch, hp⟩
  have keptY : fieldAt fx (localAddr c.cpu 320) = fieldAt my (localAddr c.cpu 320) := by
    apply readLocal c 320 (by decide)
    intro p hp
    apply frameFx p (stackHeld c (slice_inside c.stackValid (by decide : 320 + 32 ≤ 448) (by decide) p hp))
    rw [freezeWrites true preFx]
    exact fun output => disjointSlices c.stackValid (by decide : 256 + 32 ≤ 448) (by decide : 320 + 32 ≤ 448)
      (by decide) (by decide) (by decide) p ⟨output, hp⟩
  have keptCanonicalX : fieldAt fy (localAddr c.cpu 256) = fieldAt fx (localAddr c.cpu 256) := by
    apply readLocal c 256 (by decide)
    intro p hp
    apply frameFy p (stackHeld c (slice_inside c.stackValid (by decide : 256 + 32 ≤ 448) (by decide) p hp))
    rw [freezeWrites false preFy]
    exact fun output => disjointSlices c.stackValid (by decide : 256 + 32 ≤ 448) (by decide : 288 + 32 ≤ 448)
      (by decide) (by decide) (by decide) p ⟨hp, output⟩
  have canonX := freezeValueInLocals true preFx rfx
  have canonY := freezeValueInLocals false preFy rfy
  have slotX : fy.sp = localAddr c.cpu 256 := by
    change fy.sp = c.cpu.sp - 448#64 + 256#64
    rw [post.stack]
    bv_omega
  have slotY : fy.sp + 32#64 = localAddr c.cpu 288 := by
    change fy.sp + 32#64 = c.cpu.sp - 448#64 + 288#64
    rw [post.stack]
    bv_omega
  have packed : (setSignBit (encodeXLimb fy) (encodeYLimb fy)).bytes = (reference (pointAt c.cpu)).2 := by
    apply field_results (p := pointAt c.cpu) (inverse := fieldAt s (localAddr c.cpu 256))
      (x := fieldAt mx (localAddr c.cpu 288)) (y := fieldAt my (localAddr c.cpu 320))
    · exact inverse
    · simpa only [show freezeSourceOffset true = 288 from rfl, readPointCoordinates c true point] using left
    · simpa only [show freezeSourceOffset false = 320 from rfl, readPointCoordinates c false keptPoint, keptInverse] using right
    · change fieldAt fy fy.sp = _
      rw [slotX, keptCanonicalX]
      change fieldAt fx (localAddr c.cpu 256) =
        Crypto.Ed25519.Freeze.rfcFreeze (fieldAt my (localAddr c.cpu 288)) at canonX
      rw [keptX] at canonX
      exact canonX
    · change fieldAt fy (fy.sp + 32#64) = _
      rw [slotY]
      change fieldAt fy (localAddr c.cpu 288) =
        Crypto.Ed25519.Freeze.rfcFreeze (fieldAt fx (localAddr c.cpu 320)) at canonY
      rw [keptY] at canonY
      exact canonY
  have saves : SameCellsOn (saveRegion c.cpu).Contains fy.mem s.mem := by
    intro p hp
    have owned := stackHeld c (slice_inside c.stackValid (by decide : 352 + 96 ≤ 448) (by decide) p hp)
    have beforeSave {off bytes : Nat} (valid : off + bytes ≤ 448) (positive : 0 < bytes)
        (safe : off + bytes ≤ 352) : ¬(slice (stackRegion c.cpu) off bytes).Contains p :=
      fun here => disjointSlices c.stackValid valid (by decide : 352 + 96 ≤ 448)
        positive (by decide) safe p ⟨here, hp⟩
    have tmp := beforeSave (by decide : 192 + 64 ≤ 448) (by decide) (by decide)
    have one := frameX p owned (by
      rw [mulWrites true pre]
      exact not_or.mpr ⟨beforeSave (by decide : 288 + 32 ≤ 448) (by decide) (by decide), tmp⟩)
    have two := frameY p owned (by
      rw [mulWrites false preY]
      exact not_or.mpr ⟨beforeSave (by decide : 320 + 32 ≤ 448) (by decide) (by decide), tmp⟩)
    have three := frameFx p owned (by
      rw [freezeWrites true preFx]
      exact beforeSave (by decide : 256 + 32 ≤ 448) (by decide) (by decide))
    have four := frameFy p owned (by
      rw [freezeWrites false preFy]
      exact beforeSave (by decide : 288 + 32 ≤ 448) (by decide) (by decide))
    exact four.trans (three.trans (two.trans one))
  exact ⟨fy, _, ((ax.append ay).append afx).append afy, by simp only [List.length_append]; omega,
    post, rfy.status, packed, saves, ownership_append (ownership_append (ownership_append ownX ownY) ownFx) ownFy⟩

end Crypto.Ed25519.PointEncode.ARM64
