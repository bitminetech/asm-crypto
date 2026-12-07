import Proofs.BlsG2Affine.X86ChildBounds
import Proofs.BlsG2Affine.X86InverseStage
import Proofs.BlsFp2Mul.X86OuterFrame

namespace Crypto.BlsG2Affine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted local_read local_write transferred_code
  multiply_weaken restriction_subset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem child_text {c s : Cpu} (rip : s.rip = (anchor c x86MultiplyDelta).rip)
    (i : BlsFp2Mul.X86_64.Image) : BlsFp2Mul.X86_64.imageRegion s i = (Image.multiply i).region c := by
  cases i <;> simp only [BlsFp2Mul.X86_64.imageRegion, Image.region, Image.address, Image.bytes,
    BlsFp2Mul.X86_64.Image.address, rip]

private theorem product_pool {origin s : Cpu} (rip : s.rip = (anchor origin x86MultiplyDelta).rip) :
    BlsFp2Mul.X86_64.poolRegion s = Crypto.BlsFp2Inverse.X86_64.pool (inverseBase origin) := by
  unfold BlsFp2Mul.X86_64.poolRegion Crypto.BlsFp2Inverse.X86_64.pool
    Crypto.BlsFpInverse.X86_64.poolArea Crypto.BlsFpInverse.X86_64.multiplyAt
    Crypto.BlsFp2Inverse.X86_64.inverseAt Crypto.BlsFpInverse.X86_64.powAt
    Crypto.BlsFpPow.X86_64.calleeBase Crypto.BlsFpMul.X86_64.poolRegion
    inverseBase anchor at *
  rw [rip]
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
def nested_multiply_inputs {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (resultSlot : Operand) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨resultSlot, .multiply a b⟩ off) (member : (⟨resultSlot, .multiply a b⟩, off) ∈ stages)
    (writable : resultSlot.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (aCan : reduced (read (layout c.cpu) s.mem a))
    (bCan : reduced (read (layout c.cpu) s.mem b)) :
    BlsFp2Mul.X86_64.Invocation (anchor c.cpu x86MultiplyDelta).rip := by
  let sc := BlsFp2Mul.X86_64.parameters s
  let authority := restrict c.authority sc
  have ri : ∀ j, BlsFp2Mul.X86_64.imageRegion s j = (Image.multiply j).region c.cpu := child_text go.pc
  have ru : BlsFp2Mul.X86_64.outputRegion s = fp2Region ((resultSlot.address (layout c.cpu))) := by
    have dst : s.regs.get .rdi = (resultSlot.address (layout c.cpu)) := go.arg0 resultSlot rfl
    simp only [BlsFp2Mul.X86_64.outputRegion, fp2Region, dst]
  have ra : BlsFp2Mul.X86_64.leftRegion s = fp2Region ((a.address (layout c.cpu))) := by
    have src : s.regs.get .rsi = (a.address (layout c.cpu)) := go.arg1 a rfl
    simp only [BlsFp2Mul.X86_64.leftRegion, fp2Region, src]
  have rb : BlsFp2Mul.X86_64.rightRegion s = fp2Region ((b.address (layout c.cpu))) := by
    have src : s.regs.get .rdx = (b.address (layout c.cpu)) := go.arg2 b rfl
    simp only [BlsFp2Mul.X86_64.rightRegion, fp2Region, src]
  have rs : BlsFp2Mul.X86_64.stackRegion s = childFrame c.cpu 312 := child_frame_at go (by decide)
  have rl : BlsFp2Mul.X86_64.linkRegion s = regionSlice (frame c.cpu) 1160 8 := link_slice go
  have rt : BlsFp2Mul.X86_64.poolRegion s = Crypto.BlsFp2Inverse.X86_64.pool (inverseBase c.cpu) :=
    product_pool go.pc
  have sValid := child_frame_valid c (by decide : 312 ≤ 1160)
  have lValid := regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1512; decide)
  have hasStack (p : Val) (h : (childFrame c.cpu 312).Contains p) :=
    child_frame_inside c (by decide) p h
  have st (p : Val) (h : (childFrame c.cpu 312).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (hasStack p h)
  have ln (p : Val) (h : (regionSlice (frame c.cpu) 1160 8).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (link_inside (c := c) go p ((link_slice go).symm ▸ h))
  have operand {p : Val}
      (h : (BlsFp2Mul.X86_64.leftRegion s).Contains p ∨ (BlsFp2Mul.X86_64.rightRegion s).Contains p) :
      sc.protected p := by
    by_cases a : (BlsFp2Mul.X86_64.outputRegion s).Contains p
    · exact .inr (.inl a)
    · exact .inl (.inr (.inr (.inr ⟨h, a⟩)))
  have img (j : BlsFp2Mul.X86_64.Image) : j.address s = (Image.multiply j).address c.cpu :=
    congrArg Region.base (ri j)
  have innerPlace : BlsFp2Mul.X86_64.Placed s s authority := by
    constructor
    · intro j; rw [img]; exact ctx.mapped (.multiply j)
    · intro j
      rw [img]
      apply transferred_code (c.codeRights (.multiply j))
      intro p fits
      exact .inl (.inl ⟨j, by rw [ri]; exact caller_region_contains_offset _ (c.codeValid (.multiply j)) p fits⟩)
  refine {
    cpu := s
    authority := authority
    pc := go.pc
    live := go.live
    placed := innerPlace
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    leftValid := ra.symm ▸ a.valid (valid_layout c)
    rightValid := rb.symm ▸ b.valid (valid_layout c)
    outputValid := ru.symm ▸ resultSlot.valid (valid_layout c)
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := rt.symm ▸ c.poolValid
    stackCode := ?_
    outputCode := ?_
    stackLeft := by rw [rs, ra]; exact fun p h => a.outsideChild (valid_layout c) h.2 (hasStack p h.1)
    stackRight := by rw [rs, rb]; exact fun p h => b.outsideChild (valid_layout c) h.2 (hasStack p h.1)
    stackOutput := by rw [rs, ru]; exact fun p h => resultSlot.outsideChild (valid_layout c) h.2 (hasStack p h.1)
    stackLink := by rw [rs]; exact child_frame_separate c go (by decide)
    stackPool := by
      rw [rs, rt]
      exact fun p h => c.separated p (.inr (st p h.1)) (.inr (.inl (.inr (.inr h.2))))
    outputLink := ?_
    outputPool := ?_
    aliasLeft := ?_
    aliasRight := ?_
    readLeft := local_read (ra.symm ▸ read_operand c a useA) (fun _ h => operand (.inl h))
    readRight := local_read (rb.symm ▸ read_operand c b useB) (fun _ h => operand (.inr h))
    readStack := local_read (rs.symm ▸ fun p h => c.readStack p (st p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (rs.symm ▸ fun p h => c.writeStack p (st p h)) (fun _ h => .inr h)
    readPool := local_read (rt.symm ▸ (fun p h => c.readConstants p (.inr (.inr h)))) (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read (rl.symm ▸ fun p h => c.readStack p (ln p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write (ru.symm ▸ write_operand c resultSlot writable) (fun _ h => .inl h)
    leftCanonical := ?_
    rightCanonical := ?_
    leftAligned := by rw [ra]; exact operand_aligned c a
    rightAligned := by rw [rb]; exact operand_aligned c b
    outputAligned := by rw [ru]; exact operand_aligned c resultSlot
    stackAligned := nested_stack_aligned c go
    returnCanonical := continuation_canonical c go member
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := by rw [rt]; exact (kept_pool c ctx).1
    inverseValue := by rw [rt]; exact (kept_pool c ctx).2
  }
  · intro j; rw [rs, ri]
    exact fun p h => c.separated p (.inr (st p h.1)) (.inl ⟨.multiply j, h.2⟩)
  · intro j; rw [ru, ri]
    exact fun p h => c.separated p (output_exclusive c resultSlot writable p h.1) (.inl ⟨.multiply j, h.2⟩)
  · rw [ru]
    exact fun p h => resultSlot.outsideChild (valid_layout c) h.1 (link_inside (c := c) go p h.2)
  · rw [ru, rt]
    exact fun p h => c.separated p (output_exclusive c resultSlot writable p h.1) (.inr (.inl (.inr (.inr h.2))))
  · rw [ru, ra]; exact operand_alias (valid_layout c) resultSlot a
  · rw [ru, rb]; exact operand_alias (valid_layout c) resultSlot b
  · rw [ra]
    change (readFp2 (byteView s.mem) (a.address (layout c.cpu))).canonical
    unfold readFp2
    change (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address (layout c.cpu))).value < _ ∧
      (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (a.address (layout c.cpu) + 48#64)).value < _
    rw [← limbs_view, ← limbs_view]
    exact aCan
  · rw [rb]
    change (readFp2 (byteView s.mem) (b.address (layout c.cpu))).canonical
    unfold readFp2
    change (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (b.address (layout c.cpu))).value < _ ∧
      (Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (b.address (layout c.cpu) + 48#64)).value < _
    rw [← limbs_view, ← limbs_view]
    exact bCan
  · intro site
    change X86.canonical (BlsFp2Mul.X86_64.Image.wrapper.address s +
      BitVec.ofNat 64 (site.x86Offset + 5)) = true
    exact ((innerPlace.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [BlsFp2Mul.X86_64.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((innerPlace.code (BlsFp2Mul.X86_64.operationImage site.operation)).code 0
        (by cases site <;> decide +kernel)).1

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (resultSlot : Operand) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨resultSlot, .multiply a b⟩ off) (member : (⟨resultSlot, .multiply a b⟩, off) ∈ stages)
    (writable : resultSlot.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (aCan : reduced (read (layout c.cpu) s.mem a))
    (bCan : reduced (read (layout c.cpu) s.mem b)) :
    let inner := nested_multiply_inputs c ctx resultSlot a b go member writable useA useB aCan bCan
    ∃ events, ChildResult c s (BlsFp2Mul.X86_64.complete s) ⟨resultSlot, .multiply a b⟩ events ∧
      BlsFp2Mul.X86_64.CallObservation inner.cpu inner.authority events := by
  let inner := nested_multiply_inputs c ctx resultSlot a b go member writable useA useB aCan bCan
  let out := BlsFp2Mul.X86_64.complete s
  obtain ⟨events, native, result, seen⟩ := BlsFp2Mul.X86_64.full_execution inner
  have head := multiply_weaken (restriction_subset c.authority (BlsFp2Mul.X86_64.parameters s)) native
  have actual : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.multiply go.pc head (.nil _)
  have outside (p : Val) (noChild : ¬(layout c.cpu).child.Contains p)
      (noOut : ¬(resultSlot.area (layout c.cpu)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    apply native.outer_frame (restricted c.authority (BlsFp2Mul.X86_64.parameters s)) p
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
      BlsFp2Mul.reference (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes
        (readFp2 (byteView s.mem) (s.regs.get .rdx)).bytes at numeric
    rw [go.arg0 resultSlot rfl, go.arg1 a rfl, go.arg2 b rfl, ← product_reference] at numeric
    change read (layout c.cpu) out.mem resultSlot =
      Crypto.BlsFp6Mul.product (read (layout c.cpu) s.mem a) (read (layout c.cpu) s.mem b)
    simpa only [read, BlsFp6MulV.representative, BlsFp2Add.Coefficients.bytes,
      BlsFp2Add.Coefficients.values, ofLE_words, readFp2, ← limbs_view] using numeric
  · intro op distinct
    exact preserved_read (valid_layout c) distinct.symm outside

end Crypto.BlsG2Affine.X86_64
