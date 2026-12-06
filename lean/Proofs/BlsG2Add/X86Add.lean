import Proofs.BlsG2Add.X86ShortBounds
import Proofs.BlsFp2Add.X86Result
import Proofs.BlsFp2Add.X86Trace

namespace Crypto.BlsG2Add.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul (reduced add subtract)
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice_valid)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpNeg (ofLE_words)

namespace Add

open Crypto.BlsFp2Add.X86_64 (Boundary Grants Routes calleeAddr resume mem_layout)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem inputs {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 11) (a b : Operand) (go : Located base c.cpu s ⟨.add, i, a, b⟩)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
    (bCan : reduced (operandValue (layout c.cpu) (byteView s.mem) b)) :
    Boundary s ∧ Grants s c.authority ∧ BlsFp2Add.X86_64.Placed s s c.authority := by
  have r := short_regions go 64 (by decide)
  have d : BlsFp2Add.X86_64.destination s = workSlot (layout c.cpu) i := r.dest
  have l : BlsFp2Add.X86_64.left s = operandRegion (layout c.cpu) a := r.left
  have q : BlsFp2Add.X86_64.right s = operandRegion (layout c.cpu) b := r.right (by simp [Stage.callee])
  have frame : BlsFp2Add.X86_64.scratch s = shortFrame c.cpu 64 := r.stack
  have link : BlsFp2Add.X86_64.outerLink s = callSlot c.cpu := r.link
  have pc : s.rip = (anchor c.cpu .add).rip := by
    simpa only [anchor, c.pc, calleeAddress, Stage.callee, delta] using go.pc
  have poolAddr : BlsFp2Add.X86_64.modulusTable s = shortPool base := by
    change (⟨calleeAddr s.rip + BitVec.ofNat 64 BlsFpAdd.x86ModulusOffset, 48⟩ : Region) = _
    have displacement : (BitVec.ofInt 64 x86AddDelta + (calleeAddr 0#64) +
        BitVec.ofNat 64 BlsFpAdd.x86ModulusOffset) = 55424#64 := by decide +kernel
    rw [pc]
    simp only [calleeAddr, anchor, c.pc, shortPool,poolRegion,BlsG2Double.X86_64.poolRegion, Crypto.BlsFp12Conjugate.slice,
      delta, BitVec.add_zero]
    apply congrArg (fun address : Val => (⟨address, 48⟩ : Region))
    rw [BitVec.add_assoc, BitVec.add_assoc]
    have rightOffset : BitVec.ofInt 64 x86DoubleDelta + 57136#64 = 55424#64 := by decide +kernel
    rw [BitVec.add_assoc base,rightOffset]
    exact congrArg (base + ·) (by simpa only [calleeAddr,BitVec.zero_add,BitVec.add_assoc] using displacement)
  have img (j : BlsFp2Add.X86_64.Image) : j.address s = (Image.child (.addition j)).addr c.cpu := by
    cases j <;> simp only [BlsFp2Add.X86_64.Image.address, Image.addr,BlsG2Double.X86_64.Image.addr,child_location,pc,calleeAddr]
  have innerPlace : BlsFp2Add.X86_64.Placed s s c.authority := by
    constructor
    · intro j; rw [img]; exact placed.images (.child (.addition j))
    · intro j
      rw [img]
      let rights := c.codeRights (.child (.addition j))
      exact ⟨rights.code, rights.separate⟩
  have target : X86.canonical (calleeAddr s.rip) = true := by
    have text := ((innerPlace.code .coefficient).code 0 (by decide +kernel)).1
    simpa only [BlsFp2Add.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using text
  have returnOK (upper : Bool) : X86.canonical (BlsFp2Add.X86_64.resume s.rip upper) = true := by
    let off := BlsFp2Add.X86_64.callOffset upper + 5
    have fits : off < Crypto.Keccak256.byteLength BlsFp2Add.x86Instructions := by
      cases upper <;> decide +kernel
    exact ((innerPlace.code .wrapper).code off fits).1
  have onStack (p : Val) (h : (shortFrame c.cpu 64).Contains p) : (stackRegion c.cpu).Contains p :=
    spill_inside c p (short_inside c 64 (by decide) (by decide) p h)
  have onWork (p : Val) (h : (workSlot (layout c.cpu) i).Contains p) :
      (stackRegion c.cpu).Contains p :=
    work_inside c p (workSlot_inside (layout_valid c) i p h)
  have linkValid : (callSlot c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 1336+8 ≤ 2456; decide) (by decide)
  have poolValid : (shortPool base).Valid :=
    slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
  have bnd : Boundary s := {
    live := go.live
    target := target
    lowerReturn := returnOK false
    upperReturn := returnOK true
    returnCanonical := go.returnCanonical
    dstValid := d.symm ▸ workSlot_valid (layout_valid c) i
    leftValid := l.symm ▸ (region_operand c a).1
    rightValid := q.symm ▸ (region_operand c b).1
    poolValid := poolAddr.symm ▸ poolValid
    scratchValid := frame.symm ▸ short_valid c 64 (by decide) (by decide)
    returnValid := link.symm ▸ linkValid
    scratchLeft := by
      rw [frame, l]
      exact fun p h => fp2_outside_child c a p ⟨short_inside c _ (by decide) (by decide) p h.1, h.2⟩
    scratchRight := by
      rw [frame, q]
      exact fun p h => fp2_outside_child c b p ⟨short_inside c _ (by decide) (by decide) p h.1, h.2⟩
    scratchResult := by
      rw [frame, d]
      exact fun p h => fp2_outside_child c (.temporary i) p ⟨short_inside c _ (by decide) (by decide) p h.1, h.2⟩
    scratchPool := by
      rw [frame, poolAddr]
      exact fun p h => c.stackPool p ⟨onStack p h.1, short_pool_inside c p h.2⟩
    scratchReturn := by
      rw [frame, link]
      exact shortFrame_link c 64 (by decide) (by decide)
    resultPool := by
      rw [d, poolAddr]
      exact fun p h => c.stackPool p ⟨onWork p h.1, short_pool_inside c p h.2⟩
    resultReturn := by
      rw [d, link]
      exact fun p h => fp2_outside_child c (.temporary i) p ⟨short_link_inside c p h.2, h.1⟩
    leftAlias := by rw [d, l]; exact operand_alias c i a
    rightAlias := by rw [d, q]; exact operand_alias c i b
    leftBound := by
      rw [l]
      simpa only [BlsFp2Add.X86_64.readCoefficients, readFp2, mem_layout] using aCan
    rightBound := by
      rw [q]
      simpa only [BlsFp2Add.X86_64.readCoefficients, readFp2, mem_layout] using bCan
    pool := by
      have eq : (BlsFp2Add.X86_64.modulusTable s).base = (poolRegion base).base :=
        (congrArg Region.base poolAddr).trans (BitVec.add_zero _)
      rw [mem_layout, eq]
      exact ctx.modulus
  }
  refine ⟨bnd, {
    left := l.symm ▸ operand_read c a
    right := q.symm ▸ operand_read c b
    pool := poolAddr.symm ▸ fun p h => c.readPool p (short_pool_inside c p h)
    stackRead := frame.symm ▸ fun p h => c.readStack p (onStack p h)
    stackWrite := frame.symm ▸ fun p h => c.writeStack p (onStack p h)
    resultWrite := d.symm ▸ operand_write c i
    resultRead := d.symm ▸ fun p h => c.readStack p (onWork p h)
    outer := link.symm ▸ fun p h => c.readStack p (child_slot_borrow c p h)
  }, innerPlace⟩

attribute [local irreducible] BlsFp2Add.X86_64.fullRun

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem execute {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s) (ctx : Context base s)
    (i : Fin 11) (a b : Operand) (go : Located base c.cpu s ⟨.add, i, a, b⟩)
    (aCan : reduced (operandValue (layout c.cpu) (byteView s.mem) a))
    (bCan : reduced (operandValue (layout c.cpu) (byteView s.mem) b)) :
    let out := BlsFp2Add.X86_64.fullRun s
    ∃ trace, Routes s c.authority trace ∧ Path c.cpu c.authority s trace.events out ∧
      StageEffect (layout c.cpu) ⟨.add, i, a, b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = (layout c.cpu).work ∧
      out.ms = none ∧ (∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)) := by
  obtain ⟨boundary, grants, mapping⟩ := inputs c placed ctx i a b go aCan bCan
  obtain ⟨trace, walked, child⟩ := BlsFp2Add.X86_64.run boundary mapping grants
  have serial := BlsFp2Add.X86_64.serial s boundary
  have actual : Path c.cpu c.authority s trace.events (BlsFp2Add.X86_64.fullRun s) := by
    have here : s.rip = (anchor c.cpu .add).rip := by
      simpa only [anchor,c.pc,calleeAddress,Stage.callee,delta] using go.pc
    have nested : BlsG2Double.X86_64.Path (doubleAnchor c.cpu) c.authority s (trace.events ++ []) _ :=
      .addition (here.trans (child_location c.cpu .add).symm) child (.nil _)
    simpa only [List.append_nil] using Path.childSegment nested (.nil _)
  refine ⟨trace, walked, actual, ⟨?_, ?_⟩, serial.pc, ?_, serial.live, serial.saved⟩
  · have w := BlsFp2Add.X86_64.final_words s boundary
    have numeric := BlsFp2Add.coefficients_reference _ _ boundary.leftBound boundary.rightBound
    have d : s.regs.get .rdi = (workSlot (layout c.cpu) i).base := go.output
    have l : s.regs.get .rsi = (operandRegion (layout c.cpu) a).base := go.left
    have r : s.regs.get .rdx = (operandRegion (layout c.cpu) b).base := go.right (by simp [Stage.callee])
    change (readFp2 (byteView (BlsFp2Add.X86_64.fullRun s).mem) ((workSlot (layout c.cpu) i).base)).values = _
    rw [← d]
    have eq : readFp2 (byteView (BlsFp2Add.X86_64.fullRun s).mem) (s.regs.get .rdi) =
        BlsFp2Add.X86_64.carried s := by simpa only [BlsFp2Add.X86_64.destination, BlsFp2Add.X86_64.readCoefficients, mem_layout] using w
    rw [eq]
    unfold BlsFp2Add.reference BlsFpAdd.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    change _ = add (operandValue (layout c.cpu) (byteView s.mem) a) (operandValue (layout c.cpu) (byteView s.mem) b)
    rw [operandValue, operandValue, ← l, ← r]
    simpa only [BlsFp2Add.X86_64.carried, BlsFp2Add.X86_64.readCoefficients, BlsFp2Add.X86_64.left, BlsFp2Add.X86_64.right,
      mem_layout, readFp2, BlsFp2Add.Coefficients.values, add, BlsFp2Mul.subtract] using numeric
  · intro p awayChild away
    have layout := short_regions go 64 (by decide)
    have noDst : ¬ (BlsFp2Add.X86_64.destination s).Contains p := fun h => away (layout.dest ▸ h)
    have noStack : ¬ (BlsFp2Add.X86_64.scratch s).Contains p := fun h =>
      awayChild (short_inside c 64 (by decide) (by decide) p (by
        have eq : BlsFp2Add.X86_64.scratch s = shortFrame c.cpu 64 := layout.stack
        exact eq ▸ h))
    have same := BlsFp2Add.X86_64.outside_scratch_and_output s boundary p
      (caller_outside_delta _ boundary.dstValid p noDst)
      (caller_outside_delta _ boundary.scratchValid p noStack)
    rw [serial.memory, ← (BlsFp2Add.X86_64.upper_effect s boundary).memory]
    exact congrArg (fun v => some (none, v)) same
  · rw [serial.stack, go.stack, BitVec.sub_add_cancel]

end Add

end Crypto.BlsG2Add.X86_64
