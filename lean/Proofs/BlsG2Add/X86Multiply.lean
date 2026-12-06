import Proofs.BlsG2Add.X86ShortBounds
import Proofs.BlsFp6Mul.X86Operands
import Proofs.BlsFp2Mul.X86OuterFrame

namespace Crypto.BlsG2Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul (reduced product product_reference)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Crypto.BlsFp6Mul.X86_64 (restrict restricted transferred_code local_read local_write multiply_weaken restriction_subset)
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem child_text {c s : Cpu} (rip : s.rip = (anchor c .mul).rip)
    (i : BlsFp2Mul.X86_64.Image) :
    BlsFp2Mul.X86_64.imageRegion s i = imageRegion c (.child (.multiply i)) := by
  cases i <;> simp only [BlsFp2Mul.X86_64.imageRegion, imageRegion, Image.addr, Image.bytes,BlsG2Double.X86_64.Image.addr,BlsG2Double.X86_64.Image.bytes,child_location,
    BlsFp2Mul.X86_64.Image.address, rip]

def child_stack (s : Cpu) : Region := slice (stackRegion s) 1024 312

theorem child_stack_eq {c s : Cpu} (sp : s.regs.get .rsp = (layout c).work - 8#64) :
    BlsFp2Mul.X86_64.stackRegion s = child_stack c := by
  change (⟨s.regs.get .rsp - 312#64, 312⟩ : Region) = ⟨c.regs.get .rsp - 2456#64 + 1024#64, 312⟩
  rw [sp]
  congr 1
  change c.regs.get .rsp - 1112#64 - 8#64 - 312#64 = c.regs.get .rsp - 2456#64 + 1024#64
  bv_omega

theorem child_link_eq {c s : Cpu} (sp : s.regs.get .rsp = (layout c).work - 8#64) :
    BlsFp2Mul.X86_64.linkRegion s = callSlot c := by
  change (⟨s.regs.get .rsp, 8⟩ : Region) = ⟨c.regs.get .rsp - 2456#64 + 1336#64, 8⟩
  rw [sp]
  congr 1
  change c.regs.get .rsp - 1112#64 - 8#64 = _
  bv_omega

theorem small_stack_child {base : Val} (c : Invocation base) (p : Val) :
    (child_stack c.cpu).Contains p → (layout c.cpu).spill.Contains p := by
  have eq : child_stack c.cpu = shortFrame c.cpu 312 := rfl
  rw [eq]
  exact short_inside c 312 (by decide) (by decide) p

theorem small_stack_sep {base : Val} (c : Invocation base) (a : Operand) :
    (child_stack c.cpu).Disjoint (operandRegion (layout c.cpu) a) := by
  intro p ⟨inner, op⟩
  have inChild := small_stack_child c p inner
  exact fp2_outside_child c a p ⟨inChild, op⟩

def nested_multiply_inputs {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 11) (a b : Operand) (distinct : a ≠ b) (go : Located base c.cpu s ⟨.mul, i, a, b⟩)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
    (bCan : reduced (operandValue (layout c.cpu) (byteView s.mem) b)) :
    BlsFp2Mul.X86_64.Invocation (anchor c.cpu .mul).rip := by
  let sc := BlsFp2Mul.X86_64.parameters s
  let authority := restrict c.authority sc
  have ri : ∀ j, BlsFp2Mul.X86_64.imageRegion s j = imageRegion c.cpu (.child (.multiply j)) := child_text (by simpa [anchor, c.pc, calleeAddress, Stage.callee, distinct] using go.pc)
  have ru : BlsFp2Mul.X86_64.outputRegion s = workSlot (layout c.cpu) i := by
    have dst : s.regs.get .rdi = (workSlot (layout c.cpu) i).base := go.output
    rw [BlsFp2Mul.X86_64.outputRegion, dst]
    rfl
  have ra : BlsFp2Mul.X86_64.leftRegion s = operandRegion (layout c.cpu) a := by
    have src : s.regs.get .rsi = (operandRegion (layout c.cpu) a).base := go.left
    rw [BlsFp2Mul.X86_64.leftRegion, src]
    exact operand_pair _ _
  have rb : BlsFp2Mul.X86_64.rightRegion s = operandRegion (layout c.cpu) b := by
    have src : s.regs.get .rdx = (operandRegion (layout c.cpu) b).base := go.right (by simp [Stage.callee, distinct])
    rw [BlsFp2Mul.X86_64.rightRegion, src]
    exact operand_pair _ _
  have rs := child_stack_eq go.stack
  have rl := child_link_eq go.stack
  have rt : BlsFp2Mul.X86_64.poolRegion s = poolRegion base := by
    have pc : s.rip = (anchor c.cpu .mul).rip := by simpa [anchor, c.pc, calleeAddress, Stage.callee, distinct] using go.pc
    simp only [BlsFp2Mul.X86_64.poolRegion, poolRegion,BlsG2Double.X86_64.poolRegion, pc, anchor, c.pc, delta, BitVec.add_assoc]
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
  have operand {p : Val}
      (h : (BlsFp2Mul.X86_64.leftRegion s).Contains p ∨ (BlsFp2Mul.X86_64.rightRegion s).Contains p) :
      sc.protected p := by
    by_cases a : (BlsFp2Mul.X86_64.outputRegion s).Contains p
    · exact .inr (.inl a)
    · exact .inl (.inr (.inr (.inr ⟨h, a⟩)))
  have img (j : BlsFp2Mul.X86_64.Image) : j.address s = (Image.child (.multiply j)).addr c.cpu :=
    congrArg Region.base (ri j)
  have innerPlace : BlsFp2Mul.X86_64.Placed s s authority := by
    constructor
    · intro j; rw [img]; exact placed.images (.child (.multiply j))
    · intro j
      rw [img]
      let codes := c.codeRights (.child (.multiply j))
      apply transferred_code ⟨codes.code, codes.separate⟩
      intro p fits
      exact .inl (.inl ⟨j, by rw [ri]; exact caller_region_contains_offset _ (c.codeExtent (.child (.multiply j))) p fits⟩)
  refine {
    cpu := s
    authority := authority
    pc := by simpa [anchor, c.pc, calleeAddress, Stage.callee, distinct] using go.pc
    live := go.live
    placed := innerPlace
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.codeExtent (.child (.multiply j))
    leftValid := ra.symm ▸ (region_operand c a).1
    rightValid := rb.symm ▸ (region_operand c b).1
    outputValid := ru.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := rt.symm ▸ c.poolValid
    stackCode := ?_
    outputCode := ?_
    stackLeft := by rw [rs, ra]; exact small_stack_sep c a
    stackRight := by rw [rs, rb]; exact small_stack_sep c b
    stackOutput := by rw [rs, ru]; exact small_stack_sep c (.temporary i)
    stackLink := by
      rw [rs, rl]
      exact slices_disjoint _ 1024 312 1336 8 c.stackValid
        (by decide) (by change 1336+8 ≤ 2456; decide) (by decide) (by decide)
    stackPool := by rw [rs, rt]; exact fun p h => c.stackPool p ⟨st p h.1, h.2⟩
    outputLink := ?_
    outputPool := ?_
    aliasLeft := ?_
    aliasRight := ?_
    readLeft := local_read (ra.symm ▸ operand_read c a) (fun _ h => operand (.inl h))
    readRight := local_read (rb.symm ▸ operand_read c b) (fun _ h => operand (.inr h))
    readStack := local_read (rs.symm ▸ fun p h => c.readStack p (st p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (rs.symm ▸ fun p h => c.writeStack p (st p h)) (fun _ h => .inr h)
    readPool := local_read (rt.symm ▸ c.readPool) (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read (rl.symm ▸ fun p h => c.readStack p (ln p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write (ru.symm ▸ operand_write c i) (fun _ h => .inl h)
    leftCanonical := ?_
    rightCanonical := ?_
    leftAligned := by rw [ra]; exact operand_aligned c a
    rightAligned := by rw [rb]; exact operand_aligned c b
    outputAligned := by rw [ru]; exact operand_aligned c (.temporary i)
    stackAligned := nested_stack_aligned c go.stack
    returnCanonical := go.returnCanonical
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := by rw [rt]; exact ctx.modulus
    inverseValue := by rw [rt]; exact ctx.inverse
  }
  · intro j; rw [rs, ri]
    exact fun p h => c.stackCode (.child (.multiply j)) p ⟨st p h.1, h.2⟩
  · intro j; rw [ru, ri]
    exact fun p h => c.stackCode (.child (.multiply j)) p ⟨work_inside c p (dstWork p h.1), h.2⟩
  · rw [ru, rl]
    intro p h
    exact (slices_disjoint (stackRegion c.cpu) 1336 8 1344 1056 c.stackValid (by decide)
      (by change 1344+1056 ≤ 2456; decide) (by decide) (by decide)) p
      ⟨h.2, work_slice c.cpu ▸ dstWork p h.1⟩
  · rw [ru, rt]
    exact fun p h => c.stackPool p ⟨work_inside c p (dstWork p h.1), h.2⟩
  · rw [ru, ra]; exact operand_alias c i a
  · rw [ru, rb]; exact operand_alias c i b
  · rw [ra]; exact aCan
  · rw [rb]; exact bCan
  · intro site
    change X86.canonical (BlsFp2Mul.X86_64.Image.wrapper.address s +
      BitVec.ofNat 64 (site.x86Offset + 5)) = true
    exact ((innerPlace.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [BlsFp2Mul.X86_64.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((innerPlace.code (BlsFp2Mul.X86_64.operationImage site.operation)).code 0
        (by cases site <;> decide +kernel)).1

theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu} (placed : Placed c.cpu s)
    (ctx : Context base s) (i : Fin 11) (a b : Operand) (distinct : a ≠ b) (go : Located base c.cpu s ⟨.mul, i, a, b⟩)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
    (bCan : reduced (operandValue (layout c.cpu) (byteView s.mem) b)) :
    let out := BlsFp2Mul.X86_64.complete s
    ∃ events, Path c.cpu c.authority s events out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = (layout c.cpu).work ∧
      out.ms = none ∧ (∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)) ∧
      ∃ (k : Val) (invoke : BlsFp2Mul.X86_64.Invocation k), invoke.cpu = s ∧
        BlsFp2Mul.X86_64.CallObservation invoke.cpu invoke.authority events := by
  let inner := nested_multiply_inputs c placed ctx i a b distinct go aCan bCan
  have core := BlsFp2Mul.X86_64.full_execution inner
  obtain ⟨events, native, result, seen⟩ := core
  have head := multiply_weaken (restriction_subset c.authority (BlsFp2Mul.X86_64.parameters s)) native
  have actual : Path c.cpu c.authority s events (BlsFp2Mul.X86_64.complete s) := by
    have here : s.rip = (anchor c.cpu .mul).rip := by
      simpa [anchor,c.pc,calleeAddress,Stage.callee,distinct] using go.pc
    have nested : BlsG2Double.X86_64.Path (doubleAnchor c.cpu) c.authority s (_ ++ []) _ :=
      .multiply (here.trans (child_location c.cpu .mul).symm) head (.nil _)
    simpa only [List.append_nil] using Path.childSegment nested (.nil _)
  refine ⟨events, actual, ⟨?_, ?_⟩, result.returns, ?_, result.live, result.saved, _, inner, rfl, seen⟩
  · have numeric := result.value
    change (readFp2 (byteView (BlsFp2Mul.X86_64.complete s).mem) (s.regs.get .rdi)).values =
      BlsFp2Mul.reference (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes
        (readFp2 (byteView s.mem) (s.regs.get .rdx)).bytes at numeric
    change (readFp2 (byteView (BlsFp2Mul.X86_64.complete s).mem) ((workSlot (layout c.cpu) i).base)).values =
      product (operandValue (layout c.cpu) (byteView s.mem) a) (operandValue (layout c.cpu) (byteView s.mem) b)
    unfold operandValue
    rw [go.output, go.left, go.right (by simp [Stage.callee, distinct]), ← product_reference] at numeric
    change _ = product
      (BlsFp6MulV.representative (readFp2 (byteView s.mem) (operandRegion (layout c.cpu) a).base).bytes)
      (BlsFp6MulV.representative (readFp2 (byteView s.mem) (operandRegion (layout c.cpu) b).base).bytes) at numeric
    have repr (x : Crypto.BlsFp2Add.Coefficients) : BlsFp6MulV.representative x.bytes = x.values :=
      Crypto.BlsG2Double.bytes_value x
    rw [repr, repr] at numeric
    exact numeric
  · intro p childAway resultAway
    apply native.outer_frame (restricted c.authority (BlsFp2Mul.X86_64.parameters s)) p
    intro hit
    rcases hit with field | frame
    · apply resultAway
      change (fp2Region (s.regs.get .rdi)).Contains p at field
      have atDst : s.regs.get .rdi = (workSlot (layout c.cpu) i).base := go.output
      rw [atDst] at field
      exact field
    · apply childAway
      exact small_stack_child c p (child_stack_eq go.stack ▸ frame)
  · have finalStack : (BlsFp2Mul.X86_64.complete s).regs.get .rsp = s.regs.get .rsp + 8#64 :=
      result.stack
    rw [finalStack, go.stack, BitVec.sub_add_cancel]

end Crypto.BlsG2Add.X86_64
