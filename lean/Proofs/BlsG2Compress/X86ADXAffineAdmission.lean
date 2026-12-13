import Proofs.BlsG2Compress.X86ADXAffineRights

namespace Crypto.BlsG2Compress.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.BlsFp2SignBit.X86_64.ADX (childAuthority child_scoped)
open Crypto.X86_64 (byteView)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)

private theorem affine_targets {base : Val} {c : Invocation base} {s : Cpu}
    (e : AffineEntry c s) (site : Crypto.BlsG2Affine.Site) :
    canonical (Crypto.BlsG2Affine.X86_64.callee site (Callee.affine.base base)) = true := by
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
    canonical (Crypto.BlsG2Affine.X86_64.resume site.2 (Callee.affine.base base)) = true := by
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
    (affine_point c e.stable e.input).symm ▸ c.canonical
  have coefficients :
      Crypto.BlsG2Affine.X86_64.read (Crypto.BlsG2Affine.X86_64.layout s) s.mem (.input i) =
        Crypto.BlsFp6Mul.coefficients (Crypto.BlsG2Affine.X86_64.inputValue s) i := by
    fin_cases i <;> simp only [Crypto.BlsG2Affine.X86_64.read,Crypto.BlsG2Affine.X86_64.inputValue,
      Crypto.BlsFp6Neg.readFp6,Crypto.BlsFp6Neg.readFp2,Crypto.BlsFp6Neg.gatherFp6,
      Crypto.BlsFp6Neg.Coefficients.bytes,Crypto.BlsFp2Add.Coefficients.bytes,
      Crypto.BlsFp6Mul.coefficients,Crypto.BlsFp6MulV.representative,limbs_view,Crypto.BlsFpNeg.ofLE_words] <;> rfl
  rw [coefficients]
  exact affine_read_reduced _ valid i

private theorem affine_output_aligned {base : Val} {c : Invocation base} {s : Cpu}
    (e : AffineEntry c s) : (Crypto.BlsG2Affine.X86_64.layout s).outputBase.toNat % 8 = 0 := by
  change (s.regs.get .rsi).toNat % 8 = 0
  rw [e.output,congrArg Region.base (affine_area_eq c.cpu)]
  have available := c.stackAvailable
  have endStack := Crypto.HMACSHA256.frame_base_end (stack c.cpu) 264 (Nat.le_trans (by decide : 264 ≤ 1784) available)
  have align := c.stackAlign
  change (stack c.cpu - 264#64).toNat % 8 = 0
  omega

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000 in
def affine_invocation {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    Crypto.BlsG2Affine.X86_64.Invocation (Callee.affine.base base) := by
  let g := affine_geometry e
  let k := constants_stable c e.stable
  have ipOp : (Crypto.BlsG2Affine.X86_64.inputArea s).Disjoint (Crypto.BlsG2Affine.X86_64.outputArea s) := by
    rw [g.input,g.output]
    exact fun p h => c.stackInput p ⟨affineArea_inside c p h.2,h.1⟩
  have ipSt : (Crypto.BlsG2Affine.X86_64.inputArea s).Disjoint (Crypto.BlsG2Affine.X86_64.frame s) := by
    rw [g.input,g.frame]
    exact fun p h => c.stackInput p ⟨affine_spill_inside c p h.2,h.1⟩
  have opSt : (Crypto.BlsG2Affine.X86_64.outputArea s).Disjoint (Crypto.BlsG2Affine.X86_64.frame s) := by
    rw [g.output,g.frame]
    exact fun p h => affine_stack_affineArea c p h.symm
  have covered (p : Val) (h : (Crypto.BlsG2Affine.X86_64.scope s).exclusive p) : (frame c.cpu).Contains p := by
    change (Crypto.BlsG2Affine.X86_64.outputArea s).Contains p ∨ (Crypto.BlsG2Affine.X86_64.frame s).Contains p at h
    rw [g.output,g.frame] at h
    exact h.elim (affineArea_inside c p) (affine_spill_inside c p)
  have inverse := affine_inverse_address e
  have entryAnchor : s = affineAnchor base s :=
    congrArg (fun rip => {s with rip := rip}) e.pc
  have mulPool (op) : Crypto.BlsG2Affine.X86_64.multiplyPool s op = multiplyPool base s op :=
    congrArg (fun cpu => Crypto.BlsG2Affine.X86_64.multiplyPool cpu op) entryAnchor
  have sqPool (op) : Crypto.BlsG2Affine.X86_64.squarePool s op = squarePool base s op :=
    congrArg (fun cpu => Crypto.BlsG2Affine.X86_64.squarePool cpu op) entryAnchor
  refine {
    cpu := s, authority := childAuthority c.authority (Crypto.BlsG2Affine.X86_64.scope s),
    pc := e.pc, live := e.live,
    codeLoaded := fun i => (affine_image_address e.pc i).symm ▸ e.loaded (.affine i),
    codeRights := affine_child_exec e, codeValid := fun i => (affine_code_region e i).symm ▸ c.validCode (.affine i),
    permissions := child_scoped _ _, wx := fun p h w => (c.codeRights .wrapper).separate p h.1 w.1,
    stackAvailable := g.stackAvailable, stackAligned := g.stackAligned,
    inputAligned := by rw [show (Crypto.BlsG2Affine.X86_64.layout s).inputBase = _ from e.input]; exact c.alignedInput,
    outputAligned := affine_output_aligned e,
    inputValid := by rw [g.input]; exact c.validInput,
    outputValid := by rw [g.output]; exact regionSlice_valid _ 1520 192 (frame_valid c) (by change 1520+192 ≤ 1784; decide),
    incomingValid := by rw [g.incoming]; exact regionSlice_valid _ 1512 8 (frame_valid c) (by change 1512+8 ≤ 1784; decide),
    poolValid := by rw [inverse]; exact k.modulusValid,
    exponentValid := by rw [inverse]; exact k.exponentValid,
    oneValid := by rw [inverse]; exact k.oneValid,
    poolAligned := by rw [inverse]; exact k.modulusAligned,
    exponentAligned := by rw [inverse]; exact k.exponentAligned,
    inputOutput := ipOp, inputStack := ipSt, outputStack := opSt, separated := ?_,
    canonicalTarget := fun site _ => affine_targets e site.1,
    canonicalLink := affine_links e, returnCanonical := by rw [show (Crypto.BlsG2Affine.X86_64.incoming s).base = s.regs.get .rsp from rfl,e.link]; exact return_link_canonical .affine c,
    readInput := ?_, readStack := ?_, writeStack := ?_, writeOutput := ?_, readIncoming := ?_, readConstants := ?_,
    exponentMatch := by rw [inverse]; exact k.exponentValue, oneMatch := by rw [inverse]; exact k.oneValue,
    poolMatch := by rw [inverse]; exact k.modulusValue, inverseMatch := by rw [inverse]; exact k.inverseValue,
    inverseAddValid := by rw [inverse]; exact k.inverseAddValid,
    inverseNegateValid := by rw [inverse]; exact k.inverseNegateValid,
    inverseAddMatch := by rw [inverse]; exact k.inverseAddValue,
    inverseNegateMatch := by rw [inverse]; exact k.inverseNegateValue,
    multiplyPoolValid := by intro op; rw [mulPool]; exact k.multiplyValid op,
    multiplyModulus := by intro op; rw [mulPool]; exact k.multiplyModulus op,
    multiplyInverse := by rw [mulPool]; exact k.multiplyInverse,
    squarePoolValid := by intro op; rw [sqPool]; exact k.squareValid op,
    squareModulus := by intro op; rw [sqPool]; exact k.squareModulus op,
    squareInverse := by rw [sqPool]; exact k.squareInverse,
    reduced := affine_reduced e
  }
  · intro p exclusive shared
    rcases shared with ⟨i,hit⟩ | known | link | input
    · exact c.noCodeWrite p (.inr (covered p exclusive)) ⟨.affine i,(affine_code_region e i) ▸ hit⟩
    · exact c.noConstantWrite p (.inr (covered p exclusive)) (affine_const_member e p known)
    · rw [g.incoming] at link
      rcases exclusive with output | stack
      · rw [g.output] at output
        exact affineArea_nestedLink c p ⟨link,output⟩
      · rw [g.frame] at stack
        exact affine_stack_nestedLink c p ⟨stack,link⟩
    · rcases exclusive with output | stack
      · exact ipOp p ⟨input,output⟩
      · exact ipSt p ⟨input,stack⟩
  · intro p h
    have grant := c.readInput p (g.input ▸ h)
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inr h)))⟩
  · intro p h
    have grant := c.readFrame p (affine_spill_inside c p (g.frame ▸ h))
    exact ⟨grant.1,grant.2,.inr (.inr h)⟩
  · intro p h
    have grant := c.writeFrame p (affine_spill_inside c p (g.frame ▸ h))
    exact ⟨grant.1,grant.2,.inr h⟩
  · intro p h
    have grant := c.writeFrame p (affineArea_inside c p (g.output ▸ h))
    exact ⟨grant.1,grant.2,.inl h⟩
  · intro p h
    have grant := c.readFrame p (nestedLink_inside c p (g.incoming ▸ h))
    exact ⟨grant.1,grant.2,.inl (.inr (.inr (.inl h)))⟩
  · intro p h
    have grant := c.readConstants p (affine_const_member e p h)
    exact ⟨grant.1,grant.2,.inl (.inr (.inl h))⟩

theorem affine_invocation_cpu {base : Val} {c : Invocation base} {s : Cpu} (e : AffineEntry c s) :
    (affine_invocation e).cpu = s := rfl

end Crypto.BlsG2Compress.X86_64.ADX
