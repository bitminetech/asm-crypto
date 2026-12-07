import Proofs.BlsPsi2.RISCVScaleGrants

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restricted_read64)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulusWords)

private theorem scale_limb_read (s : CPU) (p : Addr) :
    readLimbs (scaleView s).mem p = readLimbs s.mem p := by
  change readLimbs (restrictMem (scaleScope s) s.mem) p = _
  simp [readLimbs,restricted_read64]

private theorem source_narrow (s : CPU) (p : Addr) :
    Crypto.BlsFp2MulFp.RISCV64.inputCoefficients (scaleView s).mem p =
      Crypto.BlsFp2MulFp.RISCV64.inputCoefficients s.mem p := by
  unfold Crypto.BlsFp2MulFp.RISCV64.inputCoefficients
  rw [scale_limb_read,scale_limb_read]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
noncomputable def scale_invocation {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t)
    (canonical : (Crypto.BlsFp2MulFp.RISCV64.inputCoefficients t.mem (scratch c.cpu).base).canonical) :
    Crypto.BlsFp2MulFp.RISCV64.Invocation (Child.scale.base base) := by
  let geo := scale_geometry e
  let win := scale_windows c
  have pool : ReadSame t.mem c.cpu.mem (scalePool base c.cpu) :=
    fun p hp => e.ctx.constant p (.inr (.inr (.inl hp)))
  have literal : ReadSame t.mem c.cpu.mem (scalarArea base) :=
    fun p hp => e.ctx.constant p (.inl hp)
  have srcBase : (Crypto.BlsFp2MulFp.RISCV64.input (scaleView t)).base = (scratch c.cpu).base := by
    exact congrArg Region.base geo.src |>.trans (BitVec.add_zero _)
  have stackCode (i : Crypto.BlsFp2MulFp.RISCV64.Image) :
      (scaleFrame c.cpu).Disjoint ((Image.scale i).extent c.cpu base) := fun p h =>
    c.separated p (.inr (scale_frame_inside c p h.1)) (.inl ⟨.scale i,h.2⟩)
  have resultCode (i : Crypto.BlsFp2MulFp.RISCV64.Image) :
      (temporary (pointArea c.cpu).base).Disjoint ((Image.scale i).extent c.cpu base) := fun p h =>
    c.separated p (.inl (win.resultInside p h.1)) (.inl ⟨.scale i,h.2⟩)
  refine {
    cpu := scaleView t, pc := e.pc, placed := scale_narrow_code e, grants := scale_grants e,
    authority := scale_scope_same t ▸ restricted_scope (scaleScope t) t.mem,
    codeValid := fun i => (scale_code_region e i).symm ▸ (e.ctx.mapped.sail (.scale i)).window.noWrap,
    constantValid := geo.pool.symm ▸ c.scalePoolWindow.extent,
    scalarValid := geo.scalar.symm ▸ c.scalarInput.extent,
    inputValid := geo.src.symm ▸ win.sourceValid, resultValid := geo.dst.symm ▸ win.resultValid,
    stackValid := geo.stack.symm ▸ scale_frame_valid c,
    stackSepCode := fun i => by rw [geo.stack,scale_code_region e i]; exact stackCode i,
    stackSepPool := ?_, stackSepScalar := ?_, stackSepInput := ?_, stackSepResult := ?_,
    resultSepScalar := ?_, resultSepCode := fun i => by rw [geo.dst,scale_code_region e i]; exact resultCode i,
    resultSepPool := ?_, inputAlias := .inr (by rw [geo.dst,geo.src]; exact scale_result_source c),
    scalarCanonical := ?_, inputCanonical := by rw [srcBase,source_narrow]; exact canonical,
    alignedStack := geo.alignedSP, alignedReturn := geo.alignedLink,
    alignedResult := geo.dst.symm ▸ win.resultAligned, alignedScalar := geo.scalar.symm ▸ c.scalarInput.aligned,
    alignedInput := geo.src.symm ▸ win.sourceAligned, modulusValue := ?_, negInverseValue := ?_
  }
  · rw [geo.stack,geo.pool]
    exact fun p h => c.separated p (.inr (scale_frame_inside c p h.1)) (.inr (.inr (.inr (.inl h.2))))
  · rw [geo.stack,geo.scalar]
    exact fun p h => c.separated p (.inr (scale_frame_inside c p h.1)) (.inr (.inl h.2))
  · rw [geo.stack,geo.src]
    exact fun p h => scale_frame_scratch c p ⟨h.1,win.sourceInside p h.2⟩
  · rw [geo.stack,geo.dst]
    exact fun p h => c.pointStack p ⟨win.resultInside p h.2,scale_frame_inside c p h.1⟩
  · rw [geo.dst,geo.scalar]
    exact fun p h => c.separated p (.inl (win.resultInside p h.1)) (.inr (.inl h.2))
  · rw [geo.dst,geo.pool]
    exact fun p h => c.separated p (.inl (win.resultInside p h.1)) (.inr (.inr (.inr (.inl h.2))))
  · rw [geo.scalar,scale_limb_read]
    have equal : readLimbs t.mem (scalarArea base).base = readLimbs c.cpu.mem (scalarArea base).base :=
      literal.limbs c.scalarInput.extent (by change 48 ≤ 48; decide)
    rw [equal]
    change (Crypto.BlsFpMul.RISCV64.readLimbs c.cpu.mem (scalarArea base).base).value < _
    rw [c.scalarValue]
    decide +kernel
  · rw [geo.pool,scale_limb_read]
    have equal : readLimbs t.mem (scalePool base c.cpu).base = readLimbs c.cpu.mem (scalePool base c.cpu).base :=
      pool.limbs c.scalePoolWindow.extent (by change 48 ≤ 56; decide)
    exact equal.trans c.scaleModulus
  · rw [geo.pool]
    change (restrictMem (scaleScope t) t.mem).read64 ((scalePool base c.cpu).base+48#64) = _
    rw [restricted_read64]
    exact (pool.word c.scalePoolWindow.extent 48 (by change 56 ≤ 56; decide)).trans c.scaleInverse

end Crypto.BlsPsi2.RISCV64
