import Proofs.BlsFp6Inverse.X86ChildBounds
import Proofs.BlsFp6Inverse.X86InverseStage
import Proofs.BlsFp2MulNr.X86Trace

namespace Crypto.BlsFp6Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

namespace NR

open Crypto.BlsFp2MulNr.X86_64
  (Boundary Grants Route complete readCoefficients field whole input output outerLink
    subtract_effect add_effect copy_effect ready_copy serial_abi result_words CallSite)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem inputs {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (i : Fin 8) (a : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off) (member : (⟨i, .nonresidue a⟩, off) ∈ stages)
    (useA : a.group ≠ .result) (useDest : (Operand.work i).group ≠ .result)
    (aCan : reduced (read (layout c.cpu) s.mem a)) :
    Boundary s ∧ Grants s c.authority ∧ BlsFp2MulNr.X86_64.Placed s s c.authority := by
  let dst := Operand.work i
  have x0 := go.arg0 dst rfl
  have x1 := go.arg1 a rfl
  have d : whole (output s) = dst.region (layout c.cpu) := by
    change Region.mk (s.regs.get .rdi) 96 = _
    rw [x0]
    rfl
  have l : whole (input s) = a.region (layout c.cpu) := by
    change Region.mk (s.regs.get .rsi) 96 = _
    rw [x1]
    rfl
  have f : BlsFp2MulNr.X86_64.stack s = childFrame c.cpu 112 := child_frame_at go (by decide)
  have link : outerLink s = regionSlice (frame c.cpu) 1160 8 := link_slice go
  have pc : s.rip = (anchor c.cpu x86NonresidueDelta).rip := go.pc
  have constantsEquiv : BlsFp2MulNr.X86_64.pool s = shortPool c.cpu := by
    unfold BlsFp2MulNr.X86_64.pool
    rw [pc]
    simp only [BlsFp2MulNr.X86_64.CallSite.callee, BlsFp2MulNr.X86_64.CallSite.delta,
      shortPool, regionSlice, anchor, field, inverseBase,
      Crypto.BlsFp2Inverse.X86_64.pool, Crypto.BlsFpInverse.X86_64.poolArea, Crypto.BlsFpMul.X86_64.poolRegion,
      Crypto.BlsFpInverse.X86_64.multiplyAt, Crypto.BlsFp2Inverse.X86_64.inverseAt,
      Crypto.BlsFpInverse.X86_64.powAt, Crypto.BlsFpPow.X86_64.calleeBase,
      BitVec.add_zero, BitVec.add_assoc]
    rfl
  have fit := dst.valid (valid_layout c)
  have img (j : BlsFp2MulNr.X86_64.Image) : j.address s = (Image.nonresidue j).address c.cpu := by
    cases j <;> simp only [BlsFp2MulNr.X86_64.Image.address, Image.address, pc]
  have innerPlace : BlsFp2MulNr.X86_64.Placed s s c.authority := by
    constructor
    · intro j; rw [img]; exact ctx.mapped (.nonresidue j)
    · intro j; rw [img]; exact c.codeRights (.nonresidue j)
  have targets (site : CallSite) : X86.canonical (site.callee s.rip) = true := by
    cases site
    · have h := ((innerPlace.code .subtract).code 0 (by decide +kernel)).1
      simpa only [BlsFp2MulNr.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
    · have h := ((innerPlace.code .addition).code 0 (by decide +kernel)).1
      simpa only [BlsFp2MulNr.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have returns (site : CallSite) : X86.canonical (site.resume s.rip) = true := by
    refine ((innerPlace.code .wrapper).code _ ?_).1
    cases site <;> decide +kernel
  have stackFrame (p : Val) (h : (childFrame c.cpu 112).Contains p) :
      (layout c.cpu).child.Contains p := child_frame_inside c (by decide) p h
  have onStack (p : Val) (h : (childFrame c.cpu 112).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (stackFrame p h)
  have linkValid := regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1704; decide)
  have poolValid := short_pool_valid c
  have bnd : Boundary s := {
    live := go.live
    sourceValid := l.symm ▸ a.valid (valid_layout c)
    outputValid := d.symm ▸ fit
    stackValid := f.symm ▸ child_frame_valid c (by decide : 112 ≤ 1160)
    poolValid := constantsEquiv.symm ▸ poolValid
    linkValid := link.symm ▸ linkValid
    shares := by
      change (whole (output s)).base = (whole (input s)).base ∨ _
      rw [d, l]
      exact operand_alias (valid_layout c) i a
    stackInput := by
      rw [f, l]
      exact fun p h => a.outsideChild (valid_layout c) h.2 (stackFrame p h.1)
    stackOutput := by
      rw [f, d]
      exact fun p h => dst.outsideChild (valid_layout c) h.2 (stackFrame p h.1)
    stackPool := by
      rw [f, constantsEquiv]
      exact fun p h => c.separated p (.inr (onStack p h.1)) (.inr (.inl (short_pool_held c p h.2)))
    stackLink := by
      rw [f]
      exact child_frame_separate c go (by decide)
    outputPool := by
      rw [d, constantsEquiv]
      exact fun p h => c.separated p (output_exclusive c i p h.1) (.inr (.inl (short_pool_held c p h.2)))
    outputLink := by
      rw [d]
      exact fun p h => dst.outsideChild (valid_layout c) h.1 (link_inside (c := c) go p h.2)
    canonicalInput := by
      change (readCoefficients (byteView s.mem) (whole (input s)).base).canonical
      rw [l]
      change (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address (layout c.cpu))).value < _ ∧
        (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address (layout c.cpu) + 48#64)).value < _
      rw [← limbs_view, ← limbs_view]
      exact aCan
    modulus := by
      rw [constantsEquiv, ← limbs_view]
      exact short_pool_match c ctx
    targets := targets
    links := returns
    returnCanonical := continuation_canonical c go member
  }
  refine ⟨bnd, ?_, innerPlace⟩
  refine ⟨l.symm ▸ read_operand c a useA, d.symm ▸ write_operand c i, ?_,
    f.symm ▸ fun p h => c.readStack p (onStack p h),
    f.symm ▸ fun p h => c.writeStack p (onStack p h),
    fun p h => c.readStack p (child_inside c p (link_inside (c := c) go p h)),
    constantsEquiv.symm ▸ fun p h => c.readConstants p (short_pool_held c p h)⟩
  have high : field (output s + 48#64) = slice (whole (output s)) 48 48 := rfl
  intro p h
  have overall := slice_inside _ 48 48 bnd.outputValid (by change 96 ≤ 96; decide) (by decide) p (high ▸ h)
  exact read_operand c dst useDest p (d ▸ overall)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem execute {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (i : Fin 8) (a : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨i, .nonresidue a⟩ off) (member : (⟨i, .nonresidue a⟩, off) ∈ stages)
    (useA : a.group ≠ .result) (useDest : (Operand.work i).group ≠ .result)
    (aCan : reduced (read (layout c.cpu) s.mem a)) :
    ∃ trace, Route s c.authority trace ∧
      ChildResult c s (complete s) ⟨i, .nonresidue a⟩ trace.events := by
  obtain ⟨boundary, grants, mapping⟩ := inputs c ctx i a go member useA useDest aCan
  have add := add_effect s boundary (subtract_effect s boundary)
  have copied := copy_effect s boundary (ready_copy s add)
  have fin := serial_abi s boundary add copied
  obtain ⟨obs, route, child⟩ := BlsFp2MulNr.X86_64.run s boundary grants mapping
  have actual : Path c.cpu c.authority s obs.events (complete s) := by
    simpa only [List.append_nil] using Path.nonresidue go.pc child (.nil _)
  have d : output s = (Operand.work i).address (layout c.cpu) := go.arg0 (.work i) rfl
  have l : input s = a.address (layout c.cpu) := go.arg1 a rfl
  have outside (p : Val) (awayChild : ¬(layout c.cpu).child.Contains p)
      (awayOutput : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      (byteView (complete s).mem).cells p = (byteView s.mem).cells p := by
    have frame : BlsFp2MulNr.X86_64.stack s = childFrame c.cpu 112 := child_frame_at go (by decide)
    have bounds : whole (output s) = (Operand.work i).region (layout c.cpu) := by rw [whole, d]; rfl
    have same := BlsFp2MulNr.X86_64.outside s boundary add copied p
      (fun h => awayChild (child_frame_inside c (by decide : 112 ≤ 1160) p (frame ▸ h)))
      (fun h => awayOutput (bounds ▸ h))
    rw [fin.memory]
    exact same
  have after := ctx.advance (c := c) (fun p offScope => outside p
    (fun stack => offScope (.inr (child_inside c p stack)))
    (fun result => offScope (output_exclusive c i p result)))
  refine ⟨obs, route, ⟨actual, after, ⟨?_, ?_⟩, outside, fin.pc, fin.stack, fin.saved, fin.live⟩⟩
  · have numeric := BlsFp2MulNr.coefficients_reference _ boundary.canonicalInput
    unfold BlsFp2MulNr.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    change read (layout c.cpu) (complete s).mem (.work i) =
      Crypto.BlsFp6Mul.nonresidue (read (layout c.cpu) s.mem a)
    simp only [read]
    rw [← d, ← l, limbs_view, limbs_view, limbs_view, limbs_view]
    change (readCoefficients (byteView (complete s).mem) (output s)).values = _
    rw [fin.memory, result_words s boundary add copied]
    exact numeric
  · intro op distinct
    exact preserved_read (valid_layout c) distinct.symm outside

end NR

end Crypto.BlsFp6Inverse.X86_64
