import Proofs.BlsPsi2.X86ADXScaleRights

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)

namespace Scale
export Crypto.BlsFp2MulFpStandard.X86_64 (Call ImageId left right dst frame outerLink scope clipped
  clipped_subset clipped_scoped wrapperRegion scalarRegion scalarImage imageAddress imageBytes bytes pool)
end Scale

abbrev scaleAccelerated : Bool := true

set_option maxRecDepth 28000 in
set_option maxHeartbeats 12000000 in
def scale_invocation {base : Val} {c : Invocation base} {s t : Cpu}
    (e : ScaleEntry c s t) (v : ScaleValues c t) :
    Scale.Call scaleAccelerated (Child.scale.base base) := by
  let g := scale_geometry e
  let w := scale_windows c
  let child := Child.scale.base base
  have src : (Scale.left t).base = (scratch c.cpu).base :=
    (congrArg Region.base g.input).trans (BitVec.add_zero _)
  have outputLiteral (r : Region) (h : ∀ p, r.Contains p → constantMember base c.cpu p) :
      (temporary (pointArea c.cpu).base).Disjoint r := fun p hp =>
    c.separated p (.inl (w.outputInside p hp.1)) (.inr (.inl (h p hp.2)))
  have stackLiteral (r : Region) (h : ∀ p, r.Contains p → constantMember base c.cpu p) :
      (scaleFrame c.cpu).Disjoint r := fun p hp =>
    c.separated p (.inr (scaleFrame_inside c p hp.1)) (.inr (.inl (h p hp.2)))
  have wrapped : Scale.wrapperRegion child = (Image.scale .wrapper).extent c.cpu base := rfl
  have nested : Scale.scalarRegion scaleAccelerated child =
      (Image.scale (Scale.scalarImage scaleAccelerated)).extent c.cpu base := rfl
  have poolAt : Scale.pool scaleAccelerated child = scalePool base c.cpu := by
    change Scale.pool scaleAccelerated (Child.scale.base base) = _
    rw [← e.pc,g.pool]
  have enough : 88 ≤ (t.regs.get .rsp).toNat := by
    rw [e.rsp, callSlot_start, BitVec.sub_sub]
    have full := c.stackAvailable
    change 1768 ≤ (c.cpu.regs.get .rsp).toNat at full
    have shape := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 256 (by omega)
    change (c.cpu.regs.get .rsp - 256#64).toNat + 256 = _ at shape
    change 88 ≤ (c.cpu.regs.get .rsp - 256#64).toNat
    omega
  have execFor (i : Image) (p : Val) (h : (i.extent c.cpu base).Contains p) :
      canonical p = true ∧ c.authority.executable p := by
    let r := i.extent c.cpu base
    have lower : r.base ≤ p := BitVec.le_def.mpr h.1
    have j : (p-r.base).toNat < r.bytes := by
      rw [BitVec.toNat_sub_of_le lower]
      have lowerNat : r.base.toNat ≤ p.toNat := h.1
      have upper : p.toNat < r.base.toNat + r.bytes := h.2
      omega
    have eq : r.base + BitVec.ofNat 64 (p-r.base).toNat = p := by
      rw [BitVec.ofNat_toNat]
      bv_omega
    have grant := (c.rights i).code _ j
    change canonical (r.base + BitVec.ofNat 64 (p-r.base).toNat) = true ∧
      c.authority.executable (r.base + BitVec.ofNat 64 (p-r.base).toNat) at grant
    rw [eq] at grant
    exact grant
  have words_view (p : Val) : Crypto.BlsFpNeg.X86_64.memoryWords t p =
      Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView t.mem) p :=
    (Crypto.BlsFp2Inverse.X86_64.memory_words t p).trans (Crypto.BlsFp2Inverse.X86_64.limbs_view t.mem p)
  have scalarCanonical : (Crypto.BlsFpNeg.X86_64.memoryWords t (Scale.right t).base).value <
      Crypto.BlsFpNeg.modulus := by
    rw [g.scalar,words_view,v.scalar]
    decide +kernel
  refine {
    cpu := t, authority := c.authority, pc := e.pc, live := e.live,
    wrapperLoaded := e.code (.scale .wrapper), scalarLoaded := e.code (.scale (Scale.scalarImage scaleAccelerated)),
    wrapperExtent := wrapped.symm ▸ c.valid (.scale .wrapper),
    scalarExtent := nested.symm ▸ c.valid (.scale (Scale.scalarImage scaleAccelerated)),
    poolExtent := by rw [poolAt]; exact c.scalePoolValid, stackExtent := g.stack.symm ▸ w.stackValid,
    leftExtent := g.input.symm ▸ w.leftValid, rightExtent := g.scalar.symm ▸ c.scalarValid,
    dstExtent := g.output.symm ▸ w.outputValid, linkExtent := g.link.symm ▸ w.linkValid,
    stackNoWrap := enough, alignedSP := g.stackAligned,
    alignedLeft := g.input.symm ▸ w.sourceAligned, alignedRight := g.scalar.symm ▸ c.scalarAligned,
    alignedOut := g.output.symm ▸ w.outputAligned,
    canonicalReturn := by change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true; rw [e.link]; exact c.links .scale,
    outputLeft := by rw [g.output,g.input]; exact scale_output_input c,
    outputRight := by rw [g.output,g.scalar]; exact outputLiteral _ (fun _ h => .inl h),
    outputWrapper := fun p h => c.separated p (.inl (w.outputInside p (g.output ▸ h.1))) (.inl ⟨.scale .wrapper,wrapped ▸ h.2⟩),
    outputScalar := fun p h => c.separated p (.inl (w.outputInside p (g.output ▸ h.1)))
      (.inl ⟨.scale (Scale.scalarImage scaleAccelerated),nested ▸ h.2⟩),
    outputPool := by rw [g.output,poolAt]; exact outputLiteral _ (fun _ h => .inr (.inr (.inl h))),
    outputLink := fun p h => c.pointStack p ⟨w.outputInside p (g.output ▸ h.1),callSlot_inside c p (g.link ▸ h.2)⟩,
    stackLeft := fun p h => scaleFrame_scratch c p ⟨g.stack ▸ h.1,w.sourceInside p (g.input ▸ h.2)⟩,
    stackRight := by rw [g.stack,g.scalar]; exact stackLiteral _ (fun _ h => .inl h),
    stackDst := fun p h => c.pointStack p ⟨w.outputInside p (g.output ▸ h.2),scaleFrame_inside c p (g.stack ▸ h.1)⟩,
    stackWrapper := fun p h => c.separated p (.inr (scaleFrame_inside c p (g.stack ▸ h.1))) (.inl ⟨.scale .wrapper,wrapped ▸ h.2⟩),
    stackScalar := fun p h => c.separated p (.inr (scaleFrame_inside c p (g.stack ▸ h.1)))
      (.inl ⟨.scale (Scale.scalarImage scaleAccelerated),nested ▸ h.2⟩),
    stackPool := by rw [g.stack,poolAt]; exact stackLiteral _ (fun _ h => .inr (.inr (.inl h))),
    stackLink := by rw [g.stack,g.link]; exact scaleFrame_callSlot c,
    execWrapper := fun p h => execFor (.scale .wrapper) p (wrapped ▸ h),
    execScalar := fun p h => execFor (.scale (Scale.scalarImage scaleAccelerated)) p (nested ▸ h),
    readLeft := fun p h => c.readStack p (scratch_inside c p (w.sourceInside p (g.input ▸ h))),
    readRight := fun p h => c.readConstants p (.inl (g.scalar ▸ h)),
    readPool := fun p h => c.readConstants p (.inr (.inr (.inl (poolAt ▸ h)))),
    readFrame := fun p h => c.readStack p (scaleFrame_inside c p (g.stack ▸ h)),
    readLink := fun p h => c.readStack p (callSlot_inside c p (g.link ▸ h)),
    writeFrame := fun p h => c.writeStack p (scaleFrame_inside c p (g.stack ▸ h)),
    writeOut := fun p h => c.writePoint p (w.outputInside p (g.output ▸ h)),
    modulusMatches := by rw [poolAt,words_view]; exact v.pool,
    canonicalLeft := ?_,
    canonicalRight := scalarCanonical,
    alignedPool := by rw [poolAt]; exact c.scalePoolAligned,
    inverseMatches := by rw [poolAt]; exact v.inverse
  }
  · intro hi
    rw [words_view]
    cases hi
    · change (Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView t.mem) ((Scale.left t).base + 0#64)).value < _
      rw [src, BitVec.add_zero]
      exact v.input.1
    · change (Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView t.mem) ((Scale.left t).base + 48#64)).value < _
      rw [src]
      exact v.input.2

end Crypto.BlsPsi2.X86_64.ADX
