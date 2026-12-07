import Proofs.BlsPsi2.X86ScaleRights

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp2SignBit.X86_64 (childAuthority child_scoped)
open Crypto.Keccak256 (byteLength)

private theorem scale_callee {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t)
    (site : Crypto.BlsFp2MulFp.Site) : canonical (Crypto.BlsFp2MulFp.X86_64.x86Callee site t.rip) = true := by
  have h := (c.rights (.scale .montgomery)).code 0 (by decide +kernel)
  have ok := h.1
  rw [BitVec.add_zero,← scale_image_address (origin := c.cpu) e.pc] at ok
  cases site <;> exact ok

private theorem scale_resumes {base : Val} {c : Invocation base} {s t : Cpu} (e : ScaleEntry c s t)
    (site : Crypto.BlsFp2MulFp.Site) : canonical (Crypto.BlsFp2MulFp.X86_64.x86Resume site t.rip) = true := by
  have fits : site.x86Offset+5 < byteLength Crypto.BlsFp2MulFp.x86Instructions := by cases site <;> decide +kernel
  have grant := (c.rights (.scale .wrapper)).code _ fits
  have ok := grant.1
  rw [← scale_image_address (origin := c.cpu) e.pc] at ok
  exact ok

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
def scale_invocation {base : Val} {c : Invocation base} {s t : Cpu}
    (e : ScaleEntry c s t) (v : ScaleValues c t) : Crypto.BlsFp2MulFp.X86_64.Invocation (Child.scale.base base) := by
  let g := scale_geometry e
  let w := scale_windows c
  have src : (Crypto.BlsFp2MulFp.X86_64.inputRegion t).base = (scratch c.cpu).base :=
    (congrArg Region.base g.input).trans (BitVec.add_zero _)
  have sep : (Crypto.BlsFp2MulFp.X86_64.outputRegion t).Disjoint (Crypto.BlsFp2MulFp.X86_64.inputRegion t) := by
    rw [g.output,g.input]
    exact scale_output_input c
  have outputLiteral (r : Region) (h : ∀ p, r.Contains p → constantMember base c.cpu p) :
      (temporary (pointArea c.cpu).base).Disjoint r := fun p hp =>
    c.separated p (.inl (w.outputInside p hp.1)) (.inr (.inl (h p hp.2)))
  have stackLiteral (r : Region) (h : ∀ p, r.Contains p → constantMember base c.cpu p) :
      (scaleFrame c.cpu).Disjoint r := fun p hp =>
    c.separated p (.inr (scaleFrame_inside c p hp.1)) (.inr (.inl (h p hp.2)))
  refine {
    cpu := t, authority := childAuthority c.authority (Crypto.BlsFp2MulFp.X86_64.parameters t),
    pc := e.pc, live := e.live, placed := scale_placement e, scopeAuthority := child_scoped _ _,
    wx := fun p x y => c.wx p x.1 y.1, codeValid := fun i => (scale_code_region e i).symm ▸ c.valid (.scale i),
    scalarValid := g.scalar.symm ▸ c.scalarValid, inputValid := g.input.symm ▸ w.leftValid,
    outputValid := g.output.symm ▸ w.outputValid, stackValid := g.stack.symm ▸ w.stackValid,
    linkValid := g.link.symm ▸ w.linkValid, poolValid := g.pool.symm ▸ c.scalePoolValid,
    stackCode := ?_, outputCode := ?_, stackScalar := ?_, stackInput := ?_, stackOutput := ?_,
    stackLink := ?_, stackPool := ?_, outputScalar := ?_, outputLink := ?_, outputPool := ?_, aliases := .inr sep,
    readScalar := ?_, readInput := ?_, readStack := ?_, writeStack := ?_, readPool := ?_, readLink := ?_,
    writeOutput := ?_, scalarCanonical := by rw [g.scalar,v.scalar]; decide +kernel,
    inputCanonical := by rw [src]; exact v.input,
    scalarAligned := g.scalar.symm ▸ c.scalarAligned, inputAligned := g.input.symm ▸ w.sourceAligned,
    outputAligned := g.output.symm ▸ w.outputAligned, stackAligned := g.stackAligned,
    returnCanonical := by change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true; rw [e.link]; exact c.links .scale,
    localCanonical := scale_resumes e, calleeCanonical := scale_callee e,
    modulusValue := by rw [g.pool]; exact v.pool,
    inverseValue := by rw [g.pool]; exact v.inverse
  }
  · intro i
    rw [g.stack,scale_code_region e i]
    exact fun p h => c.separated p (.inr (scaleFrame_inside c p h.1)) (.inl ⟨.scale i,h.2⟩)
  · intro i
    rw [g.output,scale_code_region e i]
    exact fun p h => c.separated p (.inl (w.outputInside p h.1)) (.inl ⟨.scale i,h.2⟩)
  · rw [g.stack,g.scalar]
    exact stackLiteral _ (fun _ h => .inl h)
  · rw [g.stack,g.input]
    exact fun p h => scaleFrame_scratch c p ⟨h.1,w.sourceInside p h.2⟩
  · rw [g.stack,g.output]
    exact fun p h => c.pointStack p ⟨w.outputInside p h.2,scaleFrame_inside c p h.1⟩
  · rw [g.stack,g.link]
    exact scaleFrame_callSlot c
  · rw [g.stack,g.pool]
    exact stackLiteral _ (fun _ h => .inr (.inr (.inl h)))
  · rw [g.output,g.scalar]
    exact outputLiteral _ (fun _ h => .inl h)
  · rw [g.output,g.link]
    exact fun p h => c.pointStack p ⟨w.outputInside p h.1,callSlot_inside c p h.2⟩
  · rw [g.output,g.pool]
    exact outputLiteral _ (fun _ h => .inr (.inr (.inl h)))
  · intro p h
    have grant := c.readConstants p (.inl (g.scalar ▸ h))
    have permitted : (Crypto.BlsFp2MulFp.X86_64.parameters t).protected p := by
      by_cases dst : (Crypto.BlsFp2MulFp.X86_64.outputRegion t).Contains p
      · exact .inr (.inl dst)
      · exact .inl (.inr (.inr (.inr ⟨.inr h,dst⟩)))
    exact ⟨grant.1,grant.2,permitted⟩
  · intro p h
    have grant := c.readStack p (scratch_inside c p (w.sourceInside p (g.input ▸ h)))
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inr ⟨.inl h,fun dst => sep p ⟨dst,h⟩⟩)))⟩
  · intro p h
    have grant := c.readStack p (scaleFrame_inside c p (g.stack ▸ h))
    exact ⟨grant.1,grant.2,.inr (.inr h)⟩
  · intro p h
    have grant := c.writeStack p (scaleFrame_inside c p (g.stack ▸ h))
    exact ⟨grant.1,grant.2,.inr h⟩
  · intro p h
    have grant := c.readConstants p (.inr (.inr (.inl (g.pool ▸ h))))
    exact ⟨grant.1,grant.2,.inl (.inr (.inl h))⟩
  · intro p h
    have grant := c.readStack p (callSlot_inside c p (g.link ▸ h))
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inl h)))⟩
  · intro p h
    have grant := c.writePoint p (w.outputInside p (g.output ▸ h))
    exact ⟨grant.1,grant.2,.inl h⟩

end Crypto.BlsPsi2.X86_64
