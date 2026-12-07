import Proofs.BlsG2Affine.X86ChildBounds
import Proofs.BlsG2Affine.X86InverseStage
import Proofs.BlsFp2Square.X86Trace

namespace Crypto.BlsG2Affine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted local_read local_write transferred_code
  restriction_subset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem square_text {c s : Cpu} (rip : s.rip = (anchor c x86SquareDelta).rip)
    (i : BlsFp2Square.X86_64.Image) : BlsFp2Square.X86_64.imageRegion s i = (Image.square i).region c := by
  cases i <;> simp only [BlsFp2Square.X86_64.imageRegion, Image.region, Image.address, Image.bytes,
    BlsFp2Square.X86_64.Image.address, rip]

private theorem square_pool {origin s : Cpu} (rip : s.rip = (anchor origin x86SquareDelta).rip) :
    BlsFp2Square.X86_64.poolRegion s = Crypto.BlsFp2Inverse.X86_64.pool (inverseBase origin) := by
  unfold BlsFp2Square.X86_64.poolRegion Crypto.BlsFp2Inverse.X86_64.pool
    Crypto.BlsFpInverse.X86_64.poolArea Crypto.BlsFpInverse.X86_64.multiplyAt
    Crypto.BlsFp2Inverse.X86_64.inverseAt Crypto.BlsFpInverse.X86_64.powAt
    Crypto.BlsFpPow.X86_64.calleeBase Crypto.BlsFpMul.X86_64.poolRegion inverseBase anchor at *
  rw [rip]
  apply congrArg (fun p => Region.mk p 56)
  simp only [BitVec.add_assoc]
  rfl

private theorem square_weaken {a b : Authority} (held : Crypto.BlsFp6Mul.X86_64.Subset a b)
    {start curr out : Cpu} {events}
    (path : BlsFp2Square.X86_64.Path start a curr events out) :
    BlsFp2Square.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image step _ ih => exact .segment image (Crypto.BlsFp6Mul.X86_64.field_weaken held step) ih
  | modular step _ ih => exact .modular (Crypto.BlsFp6Mul.X86_64.modular_weaken held step) ih
  | montgomery step _ ih => exact .montgomery (Crypto.BlsFp6Mul.X86_64.scalar_weaken held step) ih
  | call site live fetched atPC address permissions _ ih =>
    exact .call site live fetched atPC address (Crypto.BlsFp6Mul.X86_64.permits_weaken held permissions) ih

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
def square_invocation {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (resultSlot : Operand) (a : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨resultSlot, .square a⟩ off) (member : (⟨resultSlot, .square a⟩, off) ∈ stages)
    (writable : resultSlot.buffer ≠ .input) (useA : a.buffer ≠ .output) (useDest : resultSlot.buffer ≠ .output)
    (aCan : reduced (read (layout c.cpu) s.mem a)) :
    BlsFp2Square.X86_64.Invocation (anchor c.cpu x86SquareDelta).rip := by
  let sc := BlsFp2Square.X86_64.parameters s
  let authority := restrict c.authority sc
  have ri : ∀ j, BlsFp2Square.X86_64.imageRegion s j = (Image.square j).region c.cpu := square_text go.pc
  have ru : BlsFp2Square.X86_64.outputRegion s = fp2Region ((resultSlot.address (layout c.cpu))) := by
    have dst : s.regs.get .rdi = (resultSlot.address (layout c.cpu)) := go.arg0 resultSlot rfl
    simp only [BlsFp2Square.X86_64.outputRegion, fp2Region, dst]
  have ra : BlsFp2Square.X86_64.inputRegion s = fp2Region ((a.address (layout c.cpu))) := by
    have src : s.regs.get .rsi = (a.address (layout c.cpu)) := go.arg1 a rfl
    simp only [BlsFp2Square.X86_64.inputRegion, fp2Region, src]
  have rs : BlsFp2Square.X86_64.stackRegion s = childFrame c.cpu 312 := child_frame_at go (by decide)
  have rl : BlsFp2Square.X86_64.linkRegion s = regionSlice (frame c.cpu) 1160 8 := link_slice go
  have rt : BlsFp2Square.X86_64.poolRegion s = Crypto.BlsFp2Inverse.X86_64.pool (inverseBase c.cpu) :=
    square_pool go.pc
  have sValid := child_frame_valid c (by decide : 312 ≤ 1160)
  have lValid := regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1512; decide)
  have hasStack (p : Val) (h : (childFrame c.cpu 312).Contains p) :=
    child_frame_inside c (by decide) p h
  have st (p : Val) (h : (childFrame c.cpu 312).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (hasStack p h)
  have ln (p : Val) (h : (regionSlice (frame c.cpu) 1160 8).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (link_inside (c := c) go p ((link_slice go).symm ▸ h))
  have operand {p : Val}
      (h : (BlsFp2Square.X86_64.inputRegion s).Contains p) :
      sc.protected p := by
    by_cases a : (BlsFp2Square.X86_64.outputRegion s).Contains p
    · exact .inr (.inl a)
    · exact .inl (.inr (.inr (.inr ⟨h, a⟩)))
  have img (j : BlsFp2Square.X86_64.Image) : j.address s = (Image.square j).address c.cpu :=
    congrArg Region.base (ri j)
  have innerPlace : BlsFp2Square.X86_64.Placed s s authority := by
    constructor
    · intro j; rw [img]; exact ctx.mapped (.square j)
    · intro j
      rw [img]
      apply transferred_code (c.codeRights (.square j))
      intro p fits
      exact .inl (.inl ⟨j, by rw [ri]; exact caller_region_contains_offset _ (c.codeValid (.square j)) p fits⟩)
  refine {
    cpu := s
    authority := authority
    pc := go.pc
    live := go.live
    placed := innerPlace
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.square j)
    inputValid := ra.symm ▸ a.valid (valid_layout c)
    outputValid := ru.symm ▸ resultSlot.valid (valid_layout c)
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := rt.symm ▸ c.poolValid
    stackCode := ?_
    outputCode := ?_
    stackInput := by rw [rs, ra]; exact fun p h => a.outsideChild (valid_layout c) h.2 (hasStack p h.1)
    stackOutput := by rw [rs, ru]; exact fun p h => resultSlot.outsideChild (valid_layout c) h.2 (hasStack p h.1)
    stackLink := by rw [rs]; exact child_frame_separate c go (by decide)
    stackPool := by
      rw [rs, rt]
      exact fun p h => c.separated p (.inr (st p h.1)) (.inr (.inl (.inr (.inr h.2))))
    outputLink := ?_
    outputPool := ?_
    aliases := ?_
    readInput := local_read (ra.symm ▸ read_operand c a useA) (fun _ h => operand h)
    readStack := local_read (rs.symm ▸ fun p h => c.readStack p (st p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (rs.symm ▸ fun p h => c.writeStack p (st p h)) (fun _ h => .inr h)
    readPool := local_read (rt.symm ▸ (fun p h => c.readConstants p (.inr (.inr h)))) (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read (rl.symm ▸ fun p h => c.readStack p (ln p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write (ru.symm ▸ write_operand c resultSlot writable) (fun _ h => .inl h)
    reloadHigh := ?_
    inputCanonical := ?_
    inputAligned := by rw [ra]; exact operand_aligned c a
    outputAligned := by rw [ru]; exact operand_aligned c resultSlot
    stackAligned := nested_stack_aligned c go
    returnCanonical := continuation_canonical c go member
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := by rw [rt]; exact (kept_pool c ctx).1
    inverseValue := by rw [rt]; exact (kept_pool c ctx).2
  }
  · intro j; rw [rs, ri]
    exact fun p h => c.separated p (.inr (st p h.1)) (.inl ⟨.square j, h.2⟩)
  · intro j; rw [ru, ri]
    exact fun p h => c.separated p (output_exclusive c resultSlot writable p h.1) (.inl ⟨.square j, h.2⟩)
  · rw [ru]
    exact fun p h => resultSlot.outsideChild (valid_layout c) h.1 (link_inside (c := c) go p h.2)
  · rw [ru, rt]
    exact fun p h => c.separated p (output_exclusive c resultSlot writable p h.1) (.inr (.inl (.inr (.inr h.2))))
  · rw [ru, ra]; exact operand_alias (valid_layout c) resultSlot a
  · refine local_read ?_ (fun p hit => .inr (.inl (ru.symm ▸ ?_)))
    · intro p hit
      apply read_operand c resultSlot useDest p
      have hi : Crypto.BlsFp2Mul.fieldRegion (s.regs.get .rdi + 48#64) =
          slice (resultSlot.area (layout c.cpu)) 48 48 := by
        rw [go.arg0 resultSlot rfl]
        rfl
      rw [hi] at hit
      exact slice_inside _ _ _ (resultSlot.valid (valid_layout c)) (by change 48 + 48 ≤ 96; decide)
        (by decide) p hit
    · have hi : Crypto.BlsFp2Mul.fieldRegion (s.regs.get .rdi + 48#64) =
          slice (resultSlot.area (layout c.cpu)) 48 48 := by
        rw [go.arg0 resultSlot rfl]
        rfl
      rw [hi] at hit
      exact slice_inside _ _ _ (resultSlot.valid (valid_layout c)) (by change 48 + 48 ≤ 96; decide)
        (by decide) p hit
  · rw [ra]
    unfold BlsFp2Square.X86_64.readCoefficients
    change (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address (layout c.cpu))).value < _ ∧
      (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address (layout c.cpu) + 48#64)).value < _
    rw [← limbs_view, ← limbs_view]
    exact aCan
  · intro site
    change X86.canonical (BlsFp2Square.X86_64.Image.wrapper.address s +
      BitVec.ofNat 64 (site.x86Offset + 5)) = true
    exact ((innerPlace.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [BlsFp2Square.X86_64.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((innerPlace.code (BlsFp2Square.X86_64.operationImage site.op)).code 0
        (by cases site <;> decide +kernel)).1

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
theorem square_execution {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (resultSlot : Operand) (a : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨resultSlot, .square a⟩ off) (member : (⟨resultSlot, .square a⟩, off) ∈ stages)
    (writable : resultSlot.buffer ≠ .input) (useA : a.buffer ≠ .output) (useDest : resultSlot.buffer ≠ .output)
    (aCan : reduced (read (layout c.cpu) s.mem a)) :
    let inner := square_invocation c ctx resultSlot a go member writable useA useDest aCan
    ∃ events, ChildResult c s (BlsFp2Square.X86_64.complete s) ⟨resultSlot, .square a⟩ events ∧
      BlsFp2Square.X86_64.CallObservation inner.cpu inner.authority events := by
  let inner := square_invocation c ctx resultSlot a go member writable useA useDest aCan
  let out := BlsFp2Square.X86_64.complete s
  obtain ⟨events, native, result, seen⟩ := BlsFp2Square.X86_64.full_execution inner
  have head := square_weaken (restriction_subset c.authority (BlsFp2Square.X86_64.parameters s)) native
  have actual : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.square go.pc head (.nil _)
  have outside (p : Val) (noChild : ¬(layout c.cpu).child.Contains p)
      (noOut : ¬(resultSlot.area (layout c.cpu)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    apply native.outer_frame (restricted c.authority (BlsFp2Square.X86_64.parameters s)) p
    intro h
    rcases h with output | frame
    · change (fp2Region (s.regs.get .rdi)).Contains p at output
      rw [go.arg0 resultSlot rfl] at output
      exact noOut output
    · exact noChild (child_frame_inside c (n := 312) (by decide) p (child_frame_at go (n := 312) (by decide) ▸ frame))
  have after := ctx.advance (c := c) (fun p offScope => outside p
    (fun stack => offScope (.inr (child_inside c p stack)))
    (fun result => offScope (output_exclusive c resultSlot writable p result)))
  refine ⟨events, ⟨actual, after, ⟨?_, ?_⟩, outside, result.returns, result.stack, result.saved, result.live⟩, seen⟩
  · have numeric := result.value
    change (readFp2 (byteView out.mem) (s.regs.get .rdi)).values =
      BlsFp2Square.reference (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes at numeric
    rw [go.arg0 resultSlot rfl, go.arg1 a rfl, Crypto.BlsFp6Inverse.square_agrees] at numeric
    change read (layout c.cpu) out.mem resultSlot =
      Crypto.BlsFp6Mul.product (read (layout c.cpu) s.mem a) (read (layout c.cpu) s.mem a)
    simpa only [read, BlsFp2Add.Coefficients.bytes, BlsFp2Add.Coefficients.values,
      ofLE_words, readFp2, ← limbs_view] using numeric
  · intro op distinct
    exact preserved_read (valid_layout c) distinct.symm outside

end Crypto.BlsG2Affine.X86_64
