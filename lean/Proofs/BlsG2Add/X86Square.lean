import Proofs.BlsG2Add.X86Multiply
import Proofs.BlsFp2Square.X86Complete
import Proofs.BlsFp2Square.X86OuterFrame
import Proofs.BlsFp2Square.X86Trace

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG2Double (square_reference bytes_value)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted transferred_code local_read local_write
  field_weaken modular_weaken scalar_weaken permits_weaken restriction_subset Subset)
open Crypto.X86_64 (byteView savedReg Event)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem square_text {c s : Cpu} (rip : s.rip = (anchor c .square).rip)
    (i : BlsFp2Square.X86_64.Image) :
    BlsFp2Square.X86_64.imageRegion s i = imageRegion c (.child (.square i)) := by
  cases i <;> simp only [BlsFp2Square.X86_64.imageRegion, imageRegion, Image.addr, Image.bytes,BlsG2Double.X86_64.Image.addr,BlsG2Double.X86_64.Image.bytes,child_location,
    BlsFp2Square.X86_64.Image.address, BlsFp2Square.X86_64.x86Callee, rip]

theorem square_weaken {a b : Authority} (held : Subset a b) {start curr out : Cpu} {events}
    (path : BlsFp2Square.X86_64.Path start a curr events out) :
    BlsFp2Square.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image step _ ih => exact .segment image (field_weaken held step) ih
  | modular step _ ih => exact .modular (modular_weaken held step) ih
  | montgomery step _ ih => exact .montgomery (scalar_weaken held step) ih
  | call site live fetched atPC address permissions _ ih =>
    exact .call site live fetched atPC address (permits_weaken held permissions) ih

def nested_square_inputs {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 11) (a : Operand) (go : Located base c.cpu s ⟨.mul, i, a, a⟩)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a)) :
    BlsFp2Square.X86_64.Invocation (anchor c.cpu .square).rip := by
  let sc := BlsFp2Square.X86_64.parameters s
  let authority := restrict c.authority sc
  have ri : ∀ j, BlsFp2Square.X86_64.imageRegion s j = imageRegion c.cpu (.child (.square j)) := square_text (by simpa [anchor, c.pc, calleeAddress, Stage.callee] using go.pc)
  have ru : BlsFp2Square.X86_64.outputRegion s = workSlot (layout c.cpu) i := by
    have dst : s.regs.get .rdi = (workSlot (layout c.cpu) i).base := go.output
    rw [BlsFp2Square.X86_64.outputRegion, dst]
    rfl
  have ra : BlsFp2Square.X86_64.inputRegion s = operandRegion (layout c.cpu) a := by
    have src : s.regs.get .rsi = (operandRegion (layout c.cpu) a).base := go.left
    rw [BlsFp2Square.X86_64.inputRegion, src]
    exact operand_pair _ _
  have rs : BlsFp2Square.X86_64.stackRegion s = child_stack c.cpu := child_stack_eq go.stack
  have rl : BlsFp2Square.X86_64.linkRegion s = callSlot c.cpu := child_link_eq go.stack
  have rt : BlsFp2Square.X86_64.poolRegion s = poolRegion base := by
    have pc : s.rip = (anchor c.cpu .square).rip := by simpa [anchor, c.pc, calleeAddress, Stage.callee] using go.pc
    simp only [BlsFp2Square.X86_64.poolRegion, poolRegion,BlsG2Double.X86_64.poolRegion, pc, anchor, c.pc, delta, BitVec.add_assoc]
    rfl
  have sValid : (child_stack c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 1336 ≤ 2456; decide) (by decide)
  have lValid : (callSlot c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 1336+8 ≤ 2456; decide) (by decide)
  have st (p : Val) : (child_stack c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
    fun h => spill_inside c p (small_stack_child c p h)
  have ln (p : Val) : (callSlot c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
    slice_inside _ _ _ c.stackValid (by change 1336+8 ≤ 2456; decide) (by decide) p
  have dstWork (p : Val) : (workSlot (layout c.cpu) i).Contains p → (workRegion (layout c.cpu)).Contains p :=
    workSlot_inside (layout_valid c) i p
  have operand {p : Val} (h : (BlsFp2Square.X86_64.inputRegion s).Contains p) : sc.protected p := by
    by_cases overlaps : (BlsFp2Square.X86_64.outputRegion s).Contains p
    · exact .inr (.inl overlaps)
    · exact .inl (.inr (.inr (.inr ⟨h, overlaps⟩)))
  have img (j : BlsFp2Square.X86_64.Image) : j.address s = (Image.child (.square j)).addr c.cpu :=
    congrArg Region.base (ri j)
  have innerPlace : BlsFp2Square.X86_64.Placed s s authority := by
    constructor
    · intro j; rw [img]; exact placed.images (.child (.square j))
    · intro j
      rw [img]
      let codes := c.codeRights (.child (.square j))
      apply transferred_code ⟨codes.code, codes.separate⟩
      intro p fits
      exact .inl (.inl ⟨j, by rw [ri]; exact caller_region_contains_offset _ (c.codeExtent (.child (.square j))) p fits⟩)
  refine {
    cpu := s
    authority := authority
    pc := by simpa [anchor, c.pc, calleeAddress, Stage.callee] using go.pc
    live := go.live
    placed := innerPlace
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.codeExtent (.child (.square j))
    inputValid := ra.symm ▸ (region_operand c a).1
    outputValid := ru.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := rt.symm ▸ c.poolValid
    stackCode := ?_
    outputCode := ?_
    stackInput := by rw [rs, ra]; exact small_stack_sep c a
    stackOutput := by rw [rs, ru]; exact small_stack_sep c (.temporary i)
    stackLink := by
      rw [rs, rl]
      exact slices_disjoint _ 1024 312 1336 8 c.stackValid
        (by decide) (by change 1336+8 ≤ 2456; decide) (by decide) (by decide)
    stackPool := by rw [rs, rt]; exact fun p h => c.stackPool p ⟨st p h.1, h.2⟩
    outputLink := ?_
    outputPool := ?_
    aliases := ?_
    readInput := local_read (ra.symm ▸ operand_read c a) (fun _ h => operand h)
    readStack := local_read (rs.symm ▸ fun p h => c.readStack p (st p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (rs.symm ▸ fun p h => c.writeStack p (st p h)) (fun _ h => .inr h)
    readPool := local_read (rt.symm ▸ c.readPool) (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read (rl.symm ▸ fun p h => c.readStack p (ln p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write (ru.symm ▸ operand_write c i) (fun _ h => .inl h)
    reloadHigh := by
      apply local_read
      · change CanRead _ c.authority
        rw [go.output]
        intro p inside
        apply c.readStack p ∘ work_inside c p ∘ workSlot_inside (layout_valid c) i p
        exact slice_inside (workSlot (layout c.cpu) i) 48 48 (workSlot_valid (layout_valid c) i)
          (by change 48 + 48 ≤ 96; decide) (by decide) p inside
      · intro p inside
        apply Or.inr ∘ Or.inl
        have eq := go.output
        change (BlsFp2Square.X86_64.outputRegion s).Contains p
        rw [ru]
        rw [eq] at inside
        exact slice_inside (workSlot (layout c.cpu) i) 48 48 (workSlot_valid (layout_valid c) i)
          (by change 48 + 48 ≤ 96; decide) (by decide) p inside
    inputCanonical := ?_
    inputAligned := by rw [ra]; exact operand_aligned c a
    outputAligned := by rw [ru]; exact operand_aligned c (.temporary i)
    stackAligned := nested_stack_aligned c go.stack
    returnCanonical := go.returnCanonical
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := by rw [rt]; exact ctx.modulus
    inverseValue := by rw [rt]; exact ctx.inverse
  }
  · intro j; rw [rs, ri]
    exact fun p h => c.stackCode (.child (.square j)) p ⟨st p h.1, h.2⟩
  · intro j; rw [ru, ri]
    exact fun p h => c.stackCode (.child (.square j)) p ⟨work_inside c p (dstWork p h.1), h.2⟩
  · rw [ru, rl]
    intro p h
    exact (slices_disjoint (stackRegion c.cpu) 1336 8 1344 1056 c.stackValid (by decide)
      (by change 1344+1056 ≤ 2456; decide) (by decide) (by decide)) p
      ⟨h.2, work_slice c.cpu ▸ dstWork p h.1⟩
  · rw [ru, rt]
    exact fun p h => c.stackPool p ⟨work_inside c p (dstWork p h.1), h.2⟩
  · rw [ru, ra]; exact operand_alias c i a
  · rw [ra]; exact aCan
  · intro site
    change X86.canonical (BlsFp2Square.X86_64.Image.wrapper.address s +
      BitVec.ofNat 64 (site.x86Offset + 5)) = true
    exact ((innerPlace.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [BlsFp2Square.X86_64.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((innerPlace.code (BlsFp2Square.X86_64.operationImage site.op)).code 0
        (by cases site <;> decide +kernel)).1

theorem square_execution {base : Val} (c : Invocation base) {s : Cpu} (placed : Placed c.cpu s)
    (ctx : Context base s) (i : Fin 11) (a : Operand) (go : Located base c.cpu s ⟨.mul, i, a, a⟩)
    (canonical : reduced (operandValue (layout c.cpu) (byteView s.mem) a)) :
    let out := BlsFp2Square.X86_64.complete s
    ∃ events, Path c.cpu c.authority s events out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, a⟩ (byteView s.mem) (byteView out.mem) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = (layout c.cpu).work ∧
      out.ms = none ∧ (∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)) ∧
      ∃ (k : Val) (invoke : BlsFp2Square.X86_64.Invocation k), invoke.cpu = s ∧
        BlsFp2Square.X86_64.CallObservation invoke.cpu invoke.authority events := by
  let inner := nested_square_inputs c placed ctx i a go canonical
  obtain ⟨events, native, facts, trace⟩ := BlsFp2Square.X86_64.full_execution inner
  have widened := square_weaken (restriction_subset c.authority (BlsFp2Square.X86_64.parameters s)) native
  have location : s.rip = (anchor c.cpu .square).rip := by
    simpa [anchor, c.pc, calleeAddress, Stage.callee] using go.pc
  have actual : Path c.cpu c.authority s events (BlsFp2Square.X86_64.complete s) := by
    have nested : BlsG2Double.X86_64.Path (doubleAnchor c.cpu) c.authority s (_ ++ []) _ :=
      .square (location.trans (child_location c.cpu .square).symm) widened (.nil _)
    simpa only [List.append_nil] using Path.childSegment nested (.nil _)
  refine ⟨events, actual, ⟨?_, ?_⟩, facts.returns, ?_, facts.live, facts.saved, _, inner, rfl, trace⟩
  · have result := facts.value
    change (readFp2 (byteView (BlsFp2Square.X86_64.complete s).mem) (s.regs.get .rdi)).values =
      BlsFp2Square.reference (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes at result
    rw [go.output, go.left, ← square_reference, bytes_value] at result
    exact result
  · intro p spill work
    apply native.outer_frame (restricted c.authority (BlsFp2Square.X86_64.parameters s)) p
    rintro (field | frame)
    · apply work
      change (fp2Region (s.regs.get .rdi)).Contains p at field
      rw [go.output] at field
      exact field
    · apply spill
      exact small_stack_child c p (child_stack_eq go.stack ▸ frame)
  · have stack : (BlsFp2Square.X86_64.complete s).regs.get .rsp = s.regs.get .rsp + 8#64 := facts.stack
    rw [stack, go.stack, BitVec.sub_add_cancel]

end Crypto.BlsG2Add.X86_64
