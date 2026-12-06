import Proofs.Ed25519PublicKey.ARM64EncoderFieldTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)

structure EncoderPublicPointers (s t : Arm64.State) : Prop where
  stack : s.sp = t.sp
  output : s.readReg64 .x19 = t.readReg64 .x19
  point : s.readReg64 .x20 = t.readReg64 .x20

theorem EncoderPublicPointers.after {s t u v} (same : EncoderPublicPointers s t)
    (left : EncodeAfterCall s u) (right : EncodeAfterCall t v) : EncoderPublicPointers u v :=
  ⟨left.stack.trans (same.stack.trans right.stack.symm),
    left.outputPtr.trans (same.output.trans right.outputPtr.symm),
    left.pointPtr.trans (same.point.trans right.pointPtr.symm)⟩

private theorem EncodeCallGeometry.sameStack {s t u v : Arm64.State} {p q r p' q' r' : Word}
    (a : EncodeCallGeometry s u p q r) (b : EncodeCallGeometry t v p' q' r')
    (sp : s.sp = t.sp) : u.sp = v.sp :=
  a.stack.trans (sp.trans b.stack.symm)

set_option maxRecDepth 8192 in
private theorem xMul_public {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (c : EncoderPublicPointers (encPowered base s) (encPowered base t))
    (left : PointEncodeExecution base s) (right : PointEncodeExecution base t) :
    ∃ e, LinkedReplay (encPowered base s) e (encX base s) ∧ LinkedReplay (encPowered base t) e (encX base t) ∧ e.length ≤ 4096 := by
  have l := encXEntry_geometry base s
  have r := encXEntry_geometry base t
  exact encodeMulCall_tracePublic_count .mulX a.xLink b.xLink left.xMul right.xMul c.stack (l.sameStack r c.stack)
    (l.destination.trans ((congrArg (· + 32#64) c.stack).trans r.destination.symm))
    (l.source.trans (c.point.trans r.source.symm)) (l.other.trans (c.stack.trans r.other.symm))

set_option maxRecDepth 8192 in
private theorem yMul_public {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (c : EncoderPublicPointers (encX base s) (encX base t))
    (left : PointEncodeExecution base s) (right : PointEncodeExecution base t) :
    ∃ e, LinkedReplay (encX base s) e (encY base s) ∧ LinkedReplay (encX base t) e (encY base t) ∧ e.length ≤ 4096 := by
  have l := encYEntry_geometry base s
  have r := encYEntry_geometry base t
  exact encodeMulCall_tracePublic_count .mulY a.yLink b.yLink left.yMul right.yMul c.stack (l.sameStack r c.stack)
    (l.destination.trans ((congrArg (· + 64#64) c.stack).trans r.destination.symm))
    (l.source.trans ((congrArg (· + 32#64) c.point).trans r.source.symm))
    (l.other.trans (c.stack.trans r.other.symm))

set_option maxRecDepth 8192 in
private theorem xFreeze_public {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (c : EncoderPublicPointers (encY base s) (encY base t))
    (left : PointEncodeExecution base s) (right : PointEncodeExecution base t) :
    ∃ e, LinkedReplay (encY base s) e (encCanonX base s) ∧ LinkedReplay (encY base t) e (encCanonX base t) ∧ e.length ≤ 4096 := by
  have l := encFreezeX_geometry base s
  have r := encFreezeX_geometry base t
  have offset := congrArg (· + (32#12 : BitVec 12).zeroExtend 64) c.stack
  exact encodeFreezeCall_tracePublic_count .freezeX a.freezeX b.freezeX left.xFrozen right.xFrozen c.stack (l.sameStack r c.stack)
    (l.destination.trans (offset.trans r.destination.symm)) (l.source.trans (offset.trans r.source.symm))

set_option maxRecDepth 8192 in
private theorem yFreeze_public {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (c : EncoderPublicPointers (encCanonX base s) (encCanonX base t))
    (left : PointEncodeExecution base s) (right : PointEncodeExecution base t) :
    ∃ e, LinkedReplay (encCanonX base s) e (encCanonY base s) ∧ LinkedReplay (encCanonX base t) e (encCanonY base t) ∧ e.length ≤ 4096 := by
  have l := encFreezeY_geometry base s
  have r := encFreezeY_geometry base t
  have offset := congrArg (· + (64#12 : BitVec 12).zeroExtend 64) c.stack
  exact encodeFreezeCall_tracePublic_count .freezeY a.freezeY b.freezeY left.yFrozen right.yFrozen c.stack (l.sameStack r c.stack)
    (l.destination.trans (offset.trans r.destination.symm)) (l.source.trans (offset.trans r.source.symm))

set_option maxRecDepth 8192 in
theorem encoderFields_linkedTracePublic_count {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (p : EncoderPublicPointers (encPowered base s) (encPowered base t)) :
    EncoderPublicPointers (encCanonY base s) (encCanonY base t) ∧
      ∃ e, LinkedReplay (encPowered base s) e (encCanonY base s) ∧
        LinkedReplay (encPowered base t) e (encCanonY base t) ∧ e.length ≤ 16384 := by
  have left := pointEncode_replays base s a
  have right := pointEncode_replays base t b
  have x := p.after (encX_geometry a) (encX_geometry b)
  have y := x.after (encY_geometry a) (encY_geometry b)
  have u := y.after (encCanonX_geometry a) (encCanonX_geometry b)
  have v := u.after (encCanonY_geometry a) (encCanonY_geometry b)
  obtain ⟨ea, aX, bX, ca⟩ := xMul_public a b p left right
  obtain ⟨eb, aY, bY, cb⟩ := yMul_public a b x left right
  obtain ⟨ec, aU, bU, cc⟩ := xFreeze_public a b y left right
  obtain ⟨ed, aV, bV, cd⟩ := yFreeze_public a b u left right
  exact ⟨v, ea ++ eb ++ ec ++ ed, (((aX.append aY).append aU).append aV), (((bX.append bY).append bU).append bV), by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem encoderFields_linkedTracePublic {base s t} (a : PointEncodePlacement base s) (b : PointEncodePlacement base t)
    (p : EncoderPublicPointers (encPowered base s) (encPowered base t)) :
    EncoderPublicPointers (encCanonY base s) (encCanonY base t) ∧
      ∃ e, LinkedReplay (encPowered base s) e (encCanonY base s) ∧
        LinkedReplay (encPowered base t) e (encCanonY base t) := by
  obtain ⟨ptr, e, a', b', _⟩ := encoderFields_linkedTracePublic_count a b p
  exact ⟨ptr, e, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
