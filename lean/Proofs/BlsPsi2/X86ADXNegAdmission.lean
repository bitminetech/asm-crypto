import Proofs.BlsPsi2.X86ADXNegGeometry
import Proofs.BlsFp2NegStandard.X86Result

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)

theorem neg_placement {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t) :
    Crypto.BlsFp2NegStandard.X86_64.Placed t t c.authority := by
  refine ⟨?_,?_⟩
  · intro i
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact e.code (.negate i)
  · intro i
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact ⟨(c.rights (.negate i)).code,c.wx⟩

private theorem neg_target {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t) :
    canonical (Crypto.BlsFp2NegStandard.X86_64.calleeAddr t.rip) = true := by
  have code := (c.rights (.negate .coefficient)).code 0 (by decide +kernel)
  have k := code.1
  rw [BitVec.add_zero,← neg_image_address (origin := c.cpu) e.pc] at k
  exact k

private theorem neg_resume {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t) (hi : Bool) :
    canonical (Crypto.BlsFp2NegStandard.X86_64.resume t.rip hi) = true := by
  have fits : Crypto.BlsFp2NegStandard.X86_64.callOffset hi+5 < byteLength Crypto.BlsFp2NegStandard.x86Instructions := by
    cases hi <;> decide +kernel
  have code := (c.rights (.negate .wrapper)).code _ fits
  have k := code.1
  rw [← neg_image_address (origin := c.cpu) e.pc] at k
  exact k

theorem neg_boundary {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t)
    (sourceCanonical : (Crypto.BlsFp2NegStandard.X86_64.readCoefficients t (Crypto.BlsFp2NegStandard.X86_64.left t).base).canonical)
    (pool : Crypto.BlsFpNeg.X86_64.memoryWords t (negatePool base c.cpu).base = Crypto.BlsFpNeg.modulusWords) :
    Crypto.BlsFp2NegStandard.X86_64.Boundary t := by
  let g := neg_geometry e
  let w := scale_windows c
  refine {
    live := e.live, target := neg_target e, lowerReturn := neg_resume e false, upperReturn := neg_resume e true,
    returnCanonical := by change canonical (t.mem.readSize .q (t.regs.get .rsp)) = true; rw [e.link]; exact c.links .negate,
    dstValid := g.output.symm ▸ w.outputValid, leftValid := g.input.symm ▸ neg_source_valid c,
    poolValid := g.pool.symm ▸ c.negatePoolValid, scratchValid := g.stack.symm ▸ neg_frame_valid c,
    returnValid := g.link.symm ▸ w.linkValid, scratchLeft := ?_, scratchResult := ?_, scratchPool := ?_,
    scratchReturn := ?_, resultPool := ?_, resultReturn := ?_, leftDisjoint := ?_,
    leftBound := sourceCanonical, pool := by rw [g.pool]; exact pool
  }
  · rw [g.stack,g.input]
    exact fun p h => neg_frame_scratch c p ⟨h.1,neg_source_inside c p h.2⟩
  · rw [g.stack,g.output]
    exact fun p h => c.pointStack p ⟨w.outputInside p h.2,neg_frame_inside c p h.1⟩
  · rw [g.stack,g.pool]
    exact fun p h => c.separated p (.inr (neg_frame_inside c p h.1)) (.inr (.inl (.inr (.inr (.inr (.inl h.2))))))
  · rw [g.stack,g.link]
    exact neg_frame_link c
  · rw [g.output,g.pool]
    exact fun p h => c.separated p (.inl (w.outputInside p h.1)) (.inr (.inl (.inr (.inr (.inr (.inl h.2))))))
  · rw [g.output,g.link]
    exact fun p h => c.pointStack p ⟨w.outputInside p h.1,callSlot_inside c p h.2⟩
  · rw [g.output,g.input]
    exact fun p h => c.pointStack p ⟨w.outputInside p h.1,scratch_inside c p (neg_source_inside c p h.2)⟩

theorem neg_grants {base : Val} {c : Invocation base} {s t : Cpu} (e : NegEntry c s t) :
    Crypto.BlsFp2NegStandard.X86_64.Grants t c.authority := by
  let g := neg_geometry e
  let w := scale_windows c
  constructor
  · intro p h
    exact c.readStack p (scratch_inside c p (neg_source_inside c p (g.input ▸ h)))
  · intro p h
    exact c.readConstants p (.inr (.inr (.inr (.inl (g.pool ▸ h)))))
  · intro p h
    exact c.readStack p (neg_frame_inside c p (g.stack ▸ h))
  · intro p h
    exact c.writeStack p (neg_frame_inside c p (g.stack ▸ h))
  · intro p h
    exact c.writePoint p (w.outputInside p (g.output ▸ h))
  · intro p h
    exact c.readStack p (callSlot_inside c p (g.link ▸ h))

end Crypto.BlsPsi2.X86_64.ADX
