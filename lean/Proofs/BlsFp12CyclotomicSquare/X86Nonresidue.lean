import Proofs.BlsFp12CyclotomicSquare.X86Pool
import Proofs.BlsFp2MulNr.X86Trace

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step decode2)
open Crypto.BlsFp12MulLine (multiply2_value add2_value subtract2_value twist2_value)
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsFpNeg (ofLE_words)

namespace NR

open Crypto.BlsFp2MulNr.X86_64
  (Boundary Grants Route complete readCoefficients field whole input output outerLink
    subtract_effect add_effect copy_effect ready_copy serial_abi result_words CallSite)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem inputs {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (dst : Destination) (a : Operand) (go : Located c.cpu s ⟨dst, .nonresidue a⟩)
    (aCan : (readFp2 (byteView s.mem) (a.address (layout c.cpu))).canonical) :
    Boundary s ∧ Grants s c.authority ∧ BlsFp2MulNr.X86_64.Placed s s c.authority := by
  have r := short_regions c go 112 (by decide)
  have d : whole (output s) = fp2Region (dst.address (layout c.cpu)) := r.dest
  have l : whole (input s) = fp2Region (a.address (layout c.cpu)) := r.left
  have f : BlsFp2MulNr.X86_64.stack s = shortFrame c.cpu 112 := r.stack
  have link : outerLink s = childLink c.cpu := r.link
  have pc : s.rip = (anchor c.cpu .nonresidue).rip := go.pc
  have constantsEquiv : BlsFp2MulNr.X86_64.pool s = shortPool c.cpu := by
    unfold BlsFp2MulNr.X86_64.pool
    rw [pool_rhs, pc]
    simp only [CallSite.callee, CallSite.delta, anchor, Callee.x86Delta, field, BitVec.add_assoc]
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    rfl
  have fit := dst.valid (valid_layout c)
  have img (j : BlsFp2MulNr.X86_64.Image) : j.address s = (Image.nonresidue j).addr c.cpu := by
    cases j <;> simp only [BlsFp2MulNr.X86_64.Image.address, Image.addr, pc]
  have innerPlace : BlsFp2MulNr.X86_64.Placed s s c.authority := by
    constructor
    · intro j; rw [img]; exact placed.image (.nonresidue j)
    · intro j; rw [img]; exact placed.exec (.nonresidue j)
  have targets (site : CallSite) : X86.canonical (site.callee s.rip) = true := by
    cases site
    · have h := ((innerPlace.code .subtract).code 0 (by decide +kernel)).1
      simpa only [BlsFp2MulNr.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
    · have h := ((innerPlace.code .addition).code 0 (by decide +kernel)).1
      simpa only [BlsFp2MulNr.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have returns (site : CallSite) : X86.canonical (site.resume s.rip) = true := by
    refine ((innerPlace.code .wrapper).code _ ?_).1
    cases site <;> decide +kernel
  have stackFrame (p : Val) (h : (shortFrame c.cpu 112).Contains p) :
      (layout c.cpu).child.Contains p := short_inside c _ (by decide) (by decide) p h
  have onStack (p : Val) (h : (shortFrame c.cpu 112).Contains p) : (stack c.cpu).Contains p :=
    child_inside c p (stackFrame p h)
  have linkValid : (childLink c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 312+8 ≤ 1144; decide) (by decide)
  have poolValid : (shortPool c.cpu).Valid :=
    slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
  have bnd : Boundary s := {
    live := go.live
    sourceValid := l.symm ▸ a.valid (valid_layout c)
    outputValid := d.symm ▸ fit
    stackValid := f.symm ▸ short_valid c _ (by decide) (by decide)
    poolValid := constantsEquiv.symm ▸ poolValid
    linkValid := link.symm ▸ linkValid
    shares := by
      change (whole (output s)).base = (whole (input s)).base ∨ _
      rw [d, l]
      exact operand_alias c dst a
    stackInput := by
      rw [f, l]
      exact fun p h => fp2_outside_child c a p ⟨stackFrame p h.1, h.2⟩
    stackOutput := by
      rw [f, d]
      exact fun p h => destination_outside_child c dst p ⟨stackFrame p h.1, h.2⟩
    stackPool := by
      rw [f, constantsEquiv]
      exact fun p h => c.stackPool p ⟨onStack p h.1, short_pool_inside c p h.2⟩
    stackLink := by
      rw [f, link]
      exact shortFrame_link c _ (by decide) (by decide)
    outputPool := by
      rw [d, constantsEquiv]
      intro p h
      exact (output_held c dst p h.1).elim
        (fun stk => c.stackPool p ⟨stk, short_pool_inside c p h.2⟩)
        (fun buffer => c.resultPool p ⟨buffer, short_pool_inside c p h.2⟩)
    outputLink := by
      rw [d, link]
      exact fun p h => destination_outside_child c dst p ⟨child_link_inside c p h.2, h.1⟩
    canonicalInput := by
      change (readCoefficients (byteView s.mem) (whole (input s)).base).canonical
      rw [l]
      exact aCan
    modulus := by
      have addr : (BlsFp2MulNr.X86_64.pool s).base = (pool c.cpu).base :=
        (congrArg Region.base constantsEquiv).trans (BitVec.add_zero _)
      rw [addr]
      exact ctx.modulus
    targets := targets
    links := returns
    returnCanonical := go.returnCanonical
  }
  refine ⟨bnd, ?_, innerPlace⟩
  refine ⟨l.symm ▸ operand_read c a, d.symm ▸ operand_write c dst, ?_,
    f.symm ▸ fun p h => c.readStack p (onStack p h),
    f.symm ▸ fun p h => c.writeStack p (onStack p h),
    link.symm ▸ fun p h => c.readStack p (child_slot_borrow c p h),
    constantsEquiv.symm ▸ fun p h => c.readPool p (short_pool_inside c p h)⟩
  have high : field (output s + 48#64) = slice (whole (output s)) 48 48 := rfl
  intro p h
  have overall := slice_inside _ 48 48 bnd.outputValid (by change 96 ≤ 96; decide) (by decide) p (high ▸ h)
  exact destination_read c dst p (d ▸ overall)

theorem execute {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (dst : Destination) (a : Operand) (go : Located c.cpu s ⟨dst, .nonresidue a⟩)
    (aCan : (readFp2 (byteView s.mem) (a.address (layout c.cpu))).canonical) :
    ∃ trace, Route s c.authority trace ∧ Path c.cpu c.authority s trace.events (complete s) ∧
      Step (layout c.cpu) ⟨dst, .nonresidue a⟩ (byteView s.mem) (byteView (complete s).mem) ∧
      (complete s).rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      (complete s).regs.get .rsp = (layout c.cpu).work ∧
      (complete s).ms = none ∧ (∀ k : Fin 6, (complete s).regs.get (savedReg k) = s.regs.get (savedReg k)) ∧ Boundary s := by
  obtain ⟨boundary, grants, mapping⟩ := inputs c placed ctx dst a go aCan
  have add := add_effect s boundary (subtract_effect s boundary)
  have copied := copy_effect s boundary (ready_copy s add)
  have fin := serial_abi s boundary add copied
  obtain ⟨obs, route, child⟩ := BlsFp2MulNr.X86_64.run s boundary grants mapping
  have actual : Path c.cpu c.authority s obs.events (complete s) := by
    simpa only [List.append_nil] using Path.nonresidue go.pc child (.nil _)
  refine ⟨obs, route, actual, ⟨?_, ?_⟩, fin.pc, ?_, fin.live, fin.saved, boundary⟩
  · have dstAt : output s = dst.address (layout c.cpu) := go.output
    have lhs : input s = a.address (layout c.cpu) := go.first
    refine ⟨(read2 (layout c.cpu) (byteView s.mem) a).mulByOnePlusI, ?_, ?_⟩
    · cases a <;> rfl
    · change (readCoefficients (byteView (complete s).mem) (dst.address (layout c.cpu))).values = _
      rw [← dstAt, fin.memory, result_words s boundary add copied, lhs]
      have numeric := BlsFp2MulNr.coefficients_reference _ aCan
      exact numeric.trans (twist2_value _ aCan).symm
  · intro p awayChild awayOutput
    change ¬(fp2Region (dst.address (layout c.cpu))).Contains p at awayOutput
    have r := short_regions c go 112 (by decide)
    have frame : BlsFp2MulNr.X86_64.stack s = shortFrame c.cpu 112 := r.stack
    have d : whole (output s) = fp2Region (dst.address (layout c.cpu)) := r.dest
    have same := BlsFp2MulNr.X86_64.outside s boundary add copied p
      (fun h => awayChild (short_inside c _ (by decide) (by decide) p (frame ▸ h)))
      (fun h => awayOutput (d ▸ h))
    rw [fin.memory]
    exact same
  · rw [fin.stack, go.stack, BitVec.sub_add_cancel]

end NR

end Crypto.BlsFp12CyclotomicSquare.X86_64
