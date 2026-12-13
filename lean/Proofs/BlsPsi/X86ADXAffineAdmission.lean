import Proofs.BlsPsi.X86ADXAffineConstants

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.BlsPsi2.X86_64 (childAuthority child_scoped)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)

private theorem affine_targets {base : Val} {c : Invocation base} {s : Cpu}
    (e : AffineEntry c s) (site : Crypto.BlsG2Affine.Site) :
    canonical (Crypto.BlsG2Affine.X86_64.callee site (Child.affine.base base)) = true := by
  rcases site with ⟨out,op⟩
  cases op
  case inverse =>
    have target := (affine_child_exec e (.inverse .wrapper)).code 0 (by decide +kernel)
    have ok := target.1
    rw [BitVec.add_zero] at ok
    change canonical (s.rip+BitVec.ofInt 64 Crypto.BlsG2Affine.x86InverseDelta) = true at ok
    rw [e.pc] at ok
    exact ok
  case square =>
    have target := (affine_child_exec e (.square .wrapper)).code 0 (by decide +kernel)
    have ok := target.1
    rw [BitVec.add_zero] at ok
    change canonical (s.rip+BitVec.ofInt 64 Crypto.BlsG2Affine.x86SquareDelta) = true at ok
    rw [e.pc] at ok
    exact ok
  case multiply =>
    have target := (affine_child_exec e (.multiply .wrapper)).code 0 (by decide +kernel)
    have ok := target.1
    rw [BitVec.add_zero] at ok
    change canonical (s.rip+BitVec.ofInt 64 Crypto.BlsG2Affine.x86MultiplyDelta) = true at ok
    rw [e.pc] at ok
    exact ok

private theorem affine_links {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (site : Crypto.BlsG2Affine.Site × Nat) (h : site ∈ Crypto.BlsG2Affine.X86_64.stages) :
    canonical (Crypto.BlsG2Affine.X86_64.resume site.2 (Child.affine.base base)) = true := by
  have checked :
      Crypto.BlsG2Affine.X86_64.stages.all
        (fun x => decide (x.2+5 < byteLength Crypto.BlsG2Affine.x86Instructions)) = true := by decide +kernel
  have fits := of_decide_eq_true (List.all_eq_true.mp checked _ h)
  have executable := (affine_child_exec e .wrapper).code _ fits
  have ok := executable.1
  change canonical (s.rip+BitVec.ofNat 64 (site.2+5)) = true at ok
  rw [e.pc] at ok
  exact ok

private theorem affine_read_reduced (a : Crypto.BlsFp6Neg.Element)
    (h : Crypto.BlsG2Neg.Valid (Crypto.BlsG2Affine.coordinatePoint a)) (i : Fin 3) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsFp6Mul.coefficients a i) := by
  rcases h with ⟨x,y,z⟩
  fin_cases i
  · exact x
  · exact y
  · exact z

private theorem affine_reduced {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s)
    (i : Fin 3) : Crypto.BlsFp6Mul.reduced
      (Crypto.BlsG2Affine.X86_64.read (Crypto.BlsG2Affine.X86_64.layout s) s.mem (.input i)) := by
  have valid : Crypto.BlsG2Neg.Valid (Crypto.BlsG2Affine.X86_64.inputPoint s) :=
    (affine_input_value e).symm ▸ c.canonicalPoint
  have coefficients :
      Crypto.BlsG2Affine.X86_64.read (Crypto.BlsG2Affine.X86_64.layout s) s.mem (.input i) =
        Crypto.BlsFp6Mul.coefficients (Crypto.BlsG2Affine.X86_64.inputValue s) i := by
    fin_cases i <;> simp only [Crypto.BlsG2Affine.X86_64.read,Crypto.BlsG2Affine.X86_64.inputValue,
      Crypto.BlsFp6Neg.readFp6,Crypto.BlsFp6Neg.readFp2,Crypto.BlsFp6Neg.gatherFp6,
      Crypto.BlsFp6Neg.Coefficients.bytes,Crypto.BlsFp2Add.Coefficients.bytes,
      Crypto.BlsFp6Mul.coefficients,Crypto.BlsFp6MulV.representative,limbs_view,Crypto.BlsFpNeg.ofLE_words] <;> rfl
  rw [coefficients]
  exact affine_read_reduced _ valid i

set_option maxRecDepth 14000 in
set_option maxHeartbeats 7000000 in
def affine_invocation {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    Crypto.BlsG2Affine.X86_64.Invocation (Child.affine.base base) := by
  let g := affine_geometry e
  let k := affine_constants_match e
  have ipOp : (Crypto.BlsG2Affine.X86_64.inputArea s).Disjoint (Crypto.BlsG2Affine.X86_64.outputArea s) := by
    rw [g.input,g.output]
    exact fun p h => c.pointStack p ⟨h.1,scratch_inside c p h.2⟩
  have ipSt : (Crypto.BlsG2Affine.X86_64.inputArea s).Disjoint (Crypto.BlsG2Affine.X86_64.frame s) := by
    rw [g.input,g.frame]
    exact fun p h => c.pointStack p ⟨h.1,affine_spill_inside c p h.2⟩
  have opSt : (Crypto.BlsG2Affine.X86_64.outputArea s).Disjoint (Crypto.BlsG2Affine.X86_64.frame s) := by
    rw [g.output,g.frame]
    exact fun p h => affine_stack_scratch c p h.symm
  have covered (p : Val) (h : (Crypto.BlsG2Affine.X86_64.scope s).exclusive p) : (frame c.cpu).Contains p := by
    change (Crypto.BlsG2Affine.X86_64.outputArea s).Contains p ∨ (Crypto.BlsG2Affine.X86_64.frame s).Contains p at h
    rw [g.output,g.frame] at h
    exact h.elim (scratch_inside c p) (affine_spill_inside c p)
  have inverse := affine_inverse_address e
  refine {
    cpu := s, authority := childAuthority c.authority (Crypto.BlsG2Affine.X86_64.scope s),
    pc := e.pc, live := e.live,
    codeLoaded := fun i => (affine_image_address e.pc i).symm ▸ e.loaded (.affine i),
    codeRights := affine_child_exec e, codeValid := fun i => (affine_code_region e i).symm ▸ c.valid (.affine i),
    permissions := child_scoped _ _, wx := fun p h w => c.wx p h.1 w.1,
    stackAvailable := g.stackAvailable, stackAligned := g.stackAligned,
    inputAligned := by rw [show (Crypto.BlsG2Affine.X86_64.layout s).inputBase = _ from e.input]; exact c.pointAligned,
    outputAligned := ?_,
    inputValid := g.input.symm ▸ c.pointValid,
    outputValid := g.output.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1520+192 ≤ 1864; decide),
    incomingValid := g.incoming.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1512+8 ≤ 1864; decide),
    poolValid := by rw [inverse]; exact c.affinePoolValid,
    exponentValid := by rw [inverse]; exact c.exponentValid,
    oneValid := by rw [inverse]; exact c.affineOneValid,
    poolAligned := by rw [inverse]; exact c.affinePoolAligned,
    exponentAligned := by rw [inverse]; exact c.exponentAligned,
    inverseAddValid := by rw [inverse]; exact c.inverseAddValid,
    inverseNegateValid := by rw [inverse]; exact c.inverseNegateValid,
    inverseAddMatch := k.inverseAddMatch, inverseNegateMatch := k.inverseNegateMatch,
    multiplyPoolValid := fun op => by rw [affine_multiply_agrees e]; exact c.multiplyPoolValid op,
    squarePoolValid := fun op => by rw [affine_square_agrees e]; exact c.squarePoolValid op,
    multiplyModulus := k.multiplyModulus, multiplyInverse := k.multiplyInverse,
    squareModulus := k.squareModulus, squareInverse := k.squareInverse,
    inputOutput := ipOp, inputStack := ipSt, outputStack := opSt, separated := ?_,
    canonicalTarget := fun site _ => affine_targets e site.1,
    canonicalLink := affine_links e, returnCanonical := by rw [show (Crypto.BlsG2Affine.X86_64.incoming s).base = s.regs.get .rsp from rfl,e.link]; exact c.links .affine,
    readInput := ?_, readStack := ?_, writeStack := ?_, writeOutput := ?_, readIncoming := ?_, readConstants := ?_,
    exponentMatch := k.exponent, oneMatch := k.one, poolMatch := k.pool, inverseMatch := k.inverse,
    reduced := affine_reduced e
  }
  · change (s.regs.get .rsi).toNat % 8 = 0
    rw [e.output,affine_scratch_shape]
    have endStack := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 344
      (by have available := c.stackAvailable; change 1864 ≤ _ at available; omega)
    have align := c.stackAligned
    change (c.cpu.regs.get .rsp-344#64).toNat + 344 = (c.cpu.regs.get .rsp).toNat at endStack
    change (c.cpu.regs.get .rsp-344#64).toNat % 8 = 0
    omega
  · intro p exclusive shared
    rcases shared with ⟨i,hit⟩ | known | link | input
    · exact c.separated p (.inr (covered p exclusive)) (.inl ⟨.affine i,(affine_code_region e i) ▸ hit⟩)
    · exact c.separated p (.inr (covered p exclusive)) (.inr (.inl (affine_const_member e p known)))
    · rw [g.incoming] at link
      rcases exclusive with output | stack
      · rw [g.output] at output
        exact scratch_callSlot c p ⟨link,output⟩
      · rw [g.frame] at stack
        exact affine_stack_callSlot c p ⟨stack,link⟩
    · rcases exclusive with output | stack
      · exact ipOp p ⟨input,output⟩
      · exact ipSt p ⟨input,stack⟩
  · intro p h
    have grant := c.readPoint p (g.input ▸ h)
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inr h)))⟩
  · intro p h
    have grant := c.readStack p (affine_spill_inside c p (g.frame ▸ h))
    exact ⟨grant.1,grant.2,.inr (.inr h)⟩
  · intro p h
    have grant := c.writeStack p (affine_spill_inside c p (g.frame ▸ h))
    exact ⟨grant.1,grant.2,.inr h⟩
  · intro p h
    have grant := c.writeStack p (scratch_inside c p (g.output ▸ h))
    exact ⟨grant.1,grant.2,.inl h⟩
  · intro p h
    have grant := c.readStack p (callSlot_inside c p (g.incoming ▸ h))
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inl h)))⟩
  · intro p h
    have grant := c.readConstants p (affine_const_member e p h)
    exact ⟨grant.1,grant.2,.inl (.inr (.inl h))⟩

end Crypto.BlsPsi.X86_64.ADX
