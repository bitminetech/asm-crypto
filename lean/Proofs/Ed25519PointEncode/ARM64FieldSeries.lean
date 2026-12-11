import Proofs.Ed25519PointEncode.ARM64NativeSerial

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary)

theorem ownership_append {scope : BorrowScope} {first last : List InstructionObservation}
    (a : ∀ ev ∈ first, CallAccess scope (observedAccessEvent ev))
    (b : ∀ ev ∈ last, CallAccess scope (observedAccessEvent ev)) :
    ∀ ev ∈ first ++ last, CallAccess scope (observedAccessEvent ev) := by
  intro ev found
  exact (List.mem_append.mp found).elim (a ev) (b ev)

theorem multiplyStep {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (pre : FieldTail c s (multiplyStage x)) (tick : Nat) :
    ∃ out seen, NativePath base (stationary (borrow base c.cpu)) tick s seen out ∧
      seen.length ≤ 156 ∧ Crypto.Ed25519.FeMul.ARM64.Standard.Result (childMultiply x pre) out ∧
      EncoderTail c out ((multiplyStage x).site + 4) ∧
      (∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev)) ∧
      ∀ p, (borrow base c.cpu).protected p →
        ¬(Crypto.Ed25519.FeMul.ARM64.mulScope (multiplyRegion base).base (childMultiply x pre).cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  obtain ⟨setup, entry, localSize, _, boundAccess⟩ := fieldOwnedSerial pre
  obtain ⟨out, seen, _, run, childSize, result, post, childAccess, frame⟩ :=
    multiplyChildPath x pre (stationary (borrow base c.cpu)) (tick + setup.length)
  have prefixRun := NativePath.fromSerial (fun _ => Executable.wrapper) entry boundAccess tick
  have bound : (setup ++ seen).length ≤ 156 := by
    simp only [List.length_append, localSize]
    have args : (multiplyStage x).args.length = 3 := by cases x <;> decide
    omega
  exact ⟨out, setup ++ seen, prefixRun.append run, bound, result, post,
    ownership_append boundAccess childAccess, frame⟩

theorem freezeStep {base : Word} {c : Invocation base} {s : State} (x : Bool)
    (pre : FieldTail c s (freezeStage x)) (tick : Nat) :
    ∃ out seen, NativePath base (stationary (borrow base c.cpu)) tick s seen out ∧
      seen.length ≤ 34 ∧ Crypto.Ed25519.Freeze.ARM64.Standard.Result (childFreeze x pre) out ∧
      (Crypto.X25519.Add.ARM64.readWords out.mem
        (Crypto.Ed25519.Freeze.ARM64.Standard.resultAddr (childFreeze x pre).cpu)).bytes =
        Crypto.Ed25519.Freeze.rfcFreeze (Crypto.Ed25519.Freeze.ARM64.Standard.input (childFreeze x pre).cpu).bytes ∧
      EncoderTail c out ((freezeStage x).site + 4) ∧
      (∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev)) ∧
      ∀ p, (borrow base c.cpu).protected p →
        ¬(Crypto.Ed25519.Freeze.ARM64.Standard.freezeScope (freezeRegion base).base (childFreeze x pre).cpu).exclusive p →
        out.mem.cells p = s.mem.cells p := by
  obtain ⟨setup, entry, localSize, _, boundAccess⟩ := fieldOwnedSerial pre
  obtain ⟨out, seen, _, run, childSize, result, exactBytes, post, childAccess, frame⟩ :=
    freezeChildPath x pre (stationary (borrow base c.cpu)) (tick + setup.length)
  have prefixRun := NativePath.fromSerial (fun _ => Executable.wrapper) entry boundAccess tick
  have bound : (setup ++ seen).length ≤ 34 := by
    simp only [List.length_append, localSize]
    have args : (freezeStage x).args.length = 2 := by cases x <;> decide
    omega
  exact ⟨out, setup ++ seen, prefixRun.append run, bound, result, exactBytes, post,
    ownership_append boundAccess childAccess, frame⟩

set_option maxRecDepth 15000 in
theorem fieldSeries {base : Word} {c : Invocation base} {s : State} (pre : FieldTail c s .multiplyX)
    (tick : Nat) :
    ∃ mulX mulY freezeX freezeY seen,
      NativePath base (stationary (borrow base c.cpu)) tick s seen freezeY ∧ seen.length ≤ 380 ∧
      ∃ (preMulY : FieldTail c mulX .multiplyY) (preFreezeX : FieldTail c mulY .freezeX)
        (preFreezeY : FieldTail c freezeX .freezeY),
        Crypto.Ed25519.FeMul.ARM64.Standard.Result (childMultiply true pre) mulX ∧
        Crypto.Ed25519.FeMul.ARM64.Standard.Result (childMultiply false preMulY) mulY ∧
        Crypto.Ed25519.Freeze.ARM64.Standard.Result (childFreeze true preFreezeX) freezeX ∧
        Crypto.Ed25519.Freeze.ARM64.Standard.Result (childFreeze false preFreezeY) freezeY ∧
        EncoderTail c freezeY 112 ∧ freezeY.readReg64 .x0 = 0#64 ∧
        ∀ ev ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent ev) := by
  obtain ⟨mulX, mx, a, na, ra, preMulY, oa, _⟩ := multiplyStep true pre tick
  obtain ⟨mulY, my, b, nb, rb, preFreezeX, ob, _⟩ := multiplyStep false preMulY (tick + mx.length)
  obtain ⟨freezeX, fx, cc, nc, rc, _, preFreezeY, oc, _⟩ :=
    freezeStep true preFreezeX (tick + (mx ++ my).length)
  obtain ⟨freezeY, fy, d, nd, rd, _, post, od, _⟩ :=
    freezeStep false preFreezeY (tick + ((mx ++ my) ++ fx).length)
  have run := ((a.append b).append cc).append d
  have owned := ownership_append (ownership_append (ownership_append oa ob) oc) od
  exact ⟨mulX, mulY, freezeX, freezeY, _, run, by simp only [List.length_append]; omega,
    preMulY, preFreezeX, preFreezeY, ra, rb, rc, rd, post, rd.status, owned⟩

end Crypto.Ed25519.PointEncode.ARM64
