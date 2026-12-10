import Proofs.BlsFpSqrt.RISCVStandardSquareRights
namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_pc view_register view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints leftRegion rightRegion resultRegion constantRegion codeRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

noncomputable def squareInvocation {base : Addr} (c : Invocation base) {s : CPU} (pow : Powered c s) :
    Crypto.BlsFpMul.RISCV64.StandardCall.Invocation (calleeBase base 1) := by
  let q := squareEntry base s
  let inner := narrowedSquare base s
  have views := square_view_regions base s
  have vs := views.1
  have vo := views.2.1
  have vl := views.2.2.1
  have vr := views.2.2.2.1
  have vc := views.2.2.2.2
  have regions := square_regions pow
  have ss := regions.1
  have so := regions.2.1
  have sl := regions.2.2.1
  have sr := regions.2.2.2.1
  have sc := regions.2.2.2.2
  have st : stackRegion inner = productStack c.cpu := vs.trans ss
  have out : resultRegion inner = squareArea c.cpu := vo.trans so
  have left : leftRegion inner = candidateArea c.cpu := vl.trans sl
  have right : rightRegion inner = candidateArea c.cpu := vr.trans sr
  have constants : constantRegion inner = poolArea base := vc.trans sc
  have shape : Footprints inner := by
    have f := footprints pow
    exact ⟨vs ▸ f.stack, vo ▸ f.result, vl ▸ f.left, vr ▸ f.right, vc ▸ f.constants,
      vs ▸ vo ▸ f.resultSeparate, vs ▸ vl ▸ f.leftSeparate, vs ▸ vr ▸ f.rightSeparate,
      vs ▸ vc ▸ f.constantsSeparate, vo ▸ vl ▸ f.leftDisjoint, vo ▸ vr ▸ f.rightDisjoint⟩
  have align (k : Nat) (a : k % 8 = 0) := square_alignment c k a
  have innerFrame (k size : Nat) (valid : k + size ≤ 1216) (p : Addr)
      (hit : (regionSlice (frame c.cpu) k size).Contains p) :=
    regionSlice_inside _ _ _ c.frame_valid valid p hit
  refine {
    cpu := inner
    pc := ?_
    code := square_code pow
    codeValid := (c.imagePlacement .multiply).window.noWrap
    codeAlign := ?_
    executable := square_exec pow
    regions := shape
    separated := ?_
    stackAlign := ?_
    linkAlign := ?_
    leftAlign := ?_
    rightAlign := ?_
    resultAlign := ?_
    constantsAlign := ?_
    permissions := square_scoped base s
    leftRead := ?_
    rightRead := ?_
    constantsRead := ?_
    resultWrite := ?_
    stackRead := ?_
    stackWrite := ?_
    constants := ?_
    inverse := ?_
    rightBound := ?_ }
  · exact (view_pc _ _).trans (square_entry pow).pc
  · unfold calleeBase
    rw [BitVec.toNat_add]
    have aligned := c.codeAligned
    change ((base.toNat + (BitVec.ofInt 64 (targetDelta 1)).toNat) % 2 ^ 64) % 2 = 0
    have even : (BitVec.ofInt 64 (targetDelta 1)).toNat % 2 = 0 := by decide +kernel
    omega
  · intro p owned shared
    change (resultRegion q).Contains p ∨ (stackRegion q).Contains p at owned
    change (codeRegion (calleeBase base 1)).Contains p ∨ (constantRegion q).Contains p ∨
      (((leftRegion q).Contains p ∨ (rightRegion q).Contains p) ∧ ¬(resultRegion q).Contains p) at shared
    rcases owned with h | h
    · rcases shared with code | pool | ⟨input, noout⟩
      · have inside := innerFrame 1056 48 (by decide) p (show (squareArea c.cpu).Contains p from so ▸ h)
        exact c.separated p (.inr inside) (.inl ⟨.multiply, code⟩)
      · have inside := innerFrame 1056 48 (by decide) p (show (squareArea c.cpu).Contains p from so ▸ h)
        exact c.separated p (.inr inside) (.inr (.inr (.inr (.inl (sc ▸ pool)))))
      · exact noout h
    · rcases shared with code | pool | ⟨input, _⟩
      · have inside := innerFrame 928 80 (by decide) p (show (productStack c.cpu).Contains p from ss ▸ h)
        exact c.separated p (.inr inside) (.inl ⟨.multiply, code⟩)
      · exact (footprints pow).constantsSeparate p ⟨h, pool⟩
      · rcases input with l | r
        · exact (footprints pow).leftSeparate p ⟨h, l⟩
        · exact (footprints pow).rightSeparate p ⟨h, r⟩
  · change (q.reg 2#5).toNat % 16 = 0
    rw [(square_entry pow).stack, BitVec.toNat_sub]
    have fits := c.stackAvailable
    have aligned := c.stackAligned
    change ((2 ^ 64 - 208 + (c.cpu.reg 2#5).toNat) % 2 ^ 64) % 16 = 0
    omega
  · change (q.reg 1#5).toNat % 2 = 0
    rw [(square_entry pow).link, BitVec.toNat_add]
    have aligned := c.codeAligned
    change ((base.toNat + 58) % 2 ^ 64) % 2 = 0
    omega
  · rw [left]; exact align 1008 (by decide)
  · rw [right]; exact align 1008 (by decide)
  · rw [out]; exact align 1056 (by decide)
  · rw [constants]; exact c.pool.aligned
  · intro p hit
    have inp : (leftRegion q).Contains p := vl ▸ hit
    apply square_read pow p
    · refine .inl (.inr (.inr ⟨.inl inp, ?_⟩))
      intro o
      exact (footprints pow).leftDisjoint p ⟨o, inp⟩
    · exact c.stackRead p (innerFrame 1008 48 (by decide) p (show (candidateArea c.cpu).Contains p from sl ▸ inp))
  · intro p hit
    have inp : (rightRegion q).Contains p := vr ▸ hit
    apply square_read pow p
    · refine .inl (.inr (.inr ⟨.inr inp, ?_⟩))
      intro o
      exact (footprints pow).rightDisjoint p ⟨o, inp⟩
    · exact c.stackRead p (innerFrame 1008 48 (by decide) p (show (candidateArea c.cpu).Contains p from sr ▸ inp))
  · intro p hit
    have inp : (constantRegion q).Contains p := vc ▸ hit
    exact square_read pow p (.inl (.inr (.inl inp))) (c.poolRead p (sc ▸ inp))
  · intro p hit
    have dst : (resultRegion q).Contains p := vo ▸ hit
    exact square_write pow p (.inl dst) (c.stackWrite p (innerFrame 1056 48 (by decide) p (show (squareArea c.cpu).Contains p from so ▸ dst)))
  · intro p hit
    have dst : (stackRegion q).Contains p := vs ▸ hit
    exact square_read pow p (.inr (.inr dst)) (c.stackRead p (innerFrame 928 80 (by decide) p (show (productStack c.cpu).Contains p from ss ▸ dst)))
  · intro p hit
    have dst : (stackRegion q).Contains p := vs ▸ hit
    exact square_write pow p (.inr dst) (c.stackWrite p (innerFrame 928 80 (by decide) p (show (productStack c.cpu).Contains p from ss ▸ dst)))
  · change readLimbs inner.mem (constantRegion inner).base = _
    rw [constants]; exact (square_constants pow).1
  · change inner.mem.read64 ((constantRegion inner).base + 48#64) = _
    rw [constants]; exact (square_constants pow).2
  · change (readLimbs inner.mem (rightRegion inner).base).value < _
    rw [right]
    change (readLimbs (restrictMem (squareScope base s) q.mem) _).value < _
    rw [keeps_values, (square_entry pow).mem, pow.value]
    exact fromFp_canonical _
end Crypto.BlsFpSqrt.RISCV64.Standard
