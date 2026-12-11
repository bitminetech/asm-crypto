import Proofs.BlsG1Affine.ARMInverse
import Proofs.BlsFpMul.ARMStandardAmbient

namespace Crypto.BlsG1Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFpMul.ARM64.StandardCall
open Crypto.BlsFpMul.ARM64 (tableInput frameAddress stagedCode)

private def mulBase (base : Address) := childBase base arm64MultiplyDelta

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private noncomputable def multiply_call {base : Address} (c : Invocation base) {s : State} {off}
    (dst left right : Operand) (entry : Entered base c.cpu s ⟨dst, .multiply left right⟩ off)
    (ctx : Context base c.cpu s) (writable : dst.buffer ≠ .input)
    (useLeft : left.buffer ≠ .output) (useRight : right.buffer ≠ .output)
    (apartLeft : dst ≠ left) (apartRight : dst ≠ right)
    (canonical : reduced (read (layout c.cpu) s.mem right)) : Call (mulBase base) := by
  have x0 := entry.argument0 left rfl
  have x1 := entry.argument1 right rfl
  have x2 := entry.argument2 dst rfl
  have l : fieldRegion (Crypto.BlsFpMul.ARM64.StandardCall.leftAddr s) = left.area (layout c.cpu) := by
    rw [Crypto.BlsFpMul.ARM64.StandardCall.leftAddr, x0]; rfl
  have r : fieldRegion (Crypto.BlsFpMul.ARM64.StandardCall.rightAddr s) = right.area (layout c.cpu) := by
    rw [Crypto.BlsFpMul.ARM64.StandardCall.rightAddr, x1]; rfl
  have dstArea : fieldRegion (Crypto.BlsFpMul.ARM64.StandardCall.resultAddr s) = dst.area (layout c.cpu) := by
    rw [Crypto.BlsFpMul.ARM64.StandardCall.resultAddr, x2]; rfl
  have pool : modulusRegion (mulBase base) =
      Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseBase base) := by
    unfold mulBase Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    rw [multiply_address]
  have stack : stackRegion s = childFrame s 32 := rfl
  have inside (p : Address) (h : (stackRegion s).Contains p) :=
    child_inside c p (child_frame_inside c entry.pointers 32 (by decide) (by decide) p (stack ▸ h))
  have disjoint (i : Operand) : (stackRegion s).Disjoint (i.area (layout c.cpu)) := by
    intro p h
    exact Operand.outsideChild (valid_layout c) h.2
      (child_frame_inside c entry.pointers 32 (by decide) (by decide) p (stack ▸ h.1))
  have constants := constant_fields c ctx
  refine {
    cpu := s
    pc := entry.pc
    live := entry.live
    codeLoaded := ctx.loaded .multiply
    codeExtent := c.validCode .multiply
    constantsExtent := pool.symm ▸ c.modulusValid
    constantsMatch := ?_
    inverseMatch := ?_
    valid := ?_
    resultExtent := dstArea.symm ▸ dst.valid (valid_layout c)
    leftExtent := l.symm ▸ left.valid (valid_layout c)
    rightExtent := r.symm ▸ right.valid (valid_layout c)
    stackExtent := stack.symm ▸ child_frame_valid c entry.pointers 32 (by decide) (by decide)
    codeDisjoint := ?_
    constantsDisjoint := ?_
    leftDisjoint := by rw [dstArea, l]; exact Operand.disjoint (valid_layout c) apartLeft
    rightDisjoint := by rw [dstArea, r]; exact Operand.disjoint (valid_layout c) apartRight
    stackCode := fun p h => c.noCodeWrite p (.inr (inside p h.1)) ⟨.multiply, h.2⟩
    stackConstants := fun p h => c.noConstantWrite p (.inr (inside p h.1)) (.inr (.inr (pool ▸ h.2)))
    stackLeft := l.symm ▸ disjoint left
    stackRight := r.symm ▸ disjoint right
    stackOutput := dstArea.symm ▸ disjoint dst
    alignedResult := by rw [Crypto.BlsFpMul.ARM64.StandardCall.resultAddr, x2]; exact address_aligned c dst
    alignedLeft := by rw [Crypto.BlsFpMul.ARM64.StandardCall.leftAddr, x0]; exact address_aligned c left
    alignedRight := by rw [Crypto.BlsFpMul.ARM64.StandardCall.rightAddr, x1]; exact address_aligned c right
    alignedStack := ?_
    alignedReturn := entry.linkAligned
    readLeft := l.symm ▸ ctx.readOperand c left useLeft
    readRight := r.symm ▸ ctx.readOperand c right useRight
    readConstants := fun p h => ctx.read p (c.readConstants p (.inr (.inr (pool ▸ h))))
    writeResult := dstArea.symm ▸ ctx.writeOperand c dst writable
    readStack := fun p h => ctx.read p (c.readStack p (inside p h))
    writeStack := fun p h => ctx.write p (c.writeStack p (inside p h)) }
  · rw [pool]
    exact constants.2.2.1.trans c.modulusValue
  · rw [pool]
    exact constants.2.2.2.trans c.inverseValue
  · rw [Crypto.BlsFpMul.ARM64.StandardCall.rightAddr, x1]
    exact canonical
  · intro p h
    exact c.noCodeWrite p (writable_op c dst writable p (dstArea ▸ h.1)) ⟨.multiply, h.2⟩
  · intro p h
    exact c.noConstantWrite p (writable_op c dst writable p (dstArea ▸ h.1)) (.inr (.inr (pool ▸ h.2)))
  · unfold frameAddress
    rw [entry.pointers.work]
    change (c.cpu.sp - 240#64 - 32#64) &&& 15#64 = 0#64
    rw [BitVec.sub_sub]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ 272#64 (eq_of_beq c.alignedSP) (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem multiply_run {base : Address} (c : Invocation base) {s : State} {off}
    (dst left right : Operand) (entry : Entered base c.cpu s ⟨dst, .multiply left right⟩ off)
    (ctx : Context base c.cpu s) (writable : dst.buffer ≠ .input)
    (useLeft : left.buffer ≠ .output) (useRight : right.buffer ≠ .output)
    (apartLeft : dst ≠ left) (apartRight : dst ≠ right)
    (canonical : reduced (read (layout c.cpu) s.mem right)) :
    ∃ events, Replay (imageAt base .multiply) s stagedCode events (run s) ∧
      ChildResult base c.cpu s (run s) ⟨dst, .multiply left right⟩ events := by
  let child := multiply_call c dst left right entry ctx writable useLeft useRight apartLeft apartRight canonical
  obtain ⟨answer, facts⟩ := callSerialFacts child
  obtain ⟨events, path⟩ := pathOfCall child facts.running
  have dest := entry.argument2 dst rfl
  have x0 := entry.argument0 left rfl
  have x1 := entry.argument1 right rfl
  have destRegion : fieldRegion (Crypto.BlsFpMul.ARM64.StandardCall.resultAddr s) = dst.area (layout c.cpu) := by
    rw [Crypto.BlsFpMul.ARM64.StandardCall.resultAddr, dest]; rfl
  have spill := child_frame_inside c entry.pointers 32 (by decide) (by decide)
  have outside (p : Address) (stack : ¬(layout c.cpu).child.Contains p)
      (output : ¬(dst.area (layout c.cpu)).Contains p) : (run s).mem.cells p = s.mem.cells p := by
    change (run child.cpu).mem.cells p = _
    rw [facts.memory]
    unfold Crypto.BlsFpNeg.ARM64.writeWords
    rw [Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
      (caller_outside_delta _ child.resultExtent p (fun h => output (destRegion ▸ h)))]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
      (caller_outside_delta _ child.stackExtent p (fun h => stack (spill p h)))
  have value : read (layout c.cpu) (run s).mem dst = multiply
      (read (layout c.cpu) s.mem left) (read (layout c.cpu) s.mem right) := by
    have stored := Crypto.BlsFpMul.ARM64.StandardCall.call_result_words child answer
      (show SameCellsOn (mulScope (mulBase base) s).protected (run s).mem (run s).mem from fun _ _ => rfl)
      facts.memory
    unfold read
    rw [← dest, show (run s).mem = (run child.cpu).mem from rfl]
    change (tableInput (run s).mem (Crypto.BlsFpMul.ARM64.StandardCall.resultAddr child.cpu)).value = _
    rw [stored]
    simpa only [child, multiply_call, Crypto.BlsFpMul.ARM64.StandardCall.leftAddr, Crypto.BlsFpMul.ARM64.StandardCall.rightAddr, x0, x1, tableInput] using facts.value
  have abi : ModeledCPUABI s (run s) := facts.abi
  refine ⟨events, path, ⟨replay_linked (routine := Image.multiply) path allowedCode,
    ⟨value, fun op distinct => read_kept (valid_layout c) distinct.symm outside⟩,
    outside, facts.returnPC, facts.running, abi.stack, (Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame abi)⟩⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem multiply_pair {base : Address} (c d : Invocation base) {s t : State} {off}
    (dst a b : Operand) (left : Entered base c.cpu s ⟨dst, .multiply a b⟩ off)
    (right : Entered base d.cpu t ⟨dst, .multiply a b⟩ off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (apartA : dst ≠ a) (apartB : dst ≠ b)
    (reducedL : reduced (read (layout c.cpu) s.mem b)) (reducedR : reduced (read (layout d.cpu) t.mem b))
    (shared : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ 456 ∧
      ChildResult base c.cpu s outL ⟨dst, .multiply a b⟩ events ∧
      ChildResult base d.cpu t outR ⟨dst, .multiply a b⟩ events := by
  obtain ⟨l, pathL, resultL⟩ := multiply_run c dst a b left ctxL writable useA useB apartA apartB reducedL
  obtain ⟨r, pathR, resultR⟩ := multiply_run d dst a b right ctxR writable useA useB apartA apartB reducedR
  have sharedRegisters : PublicRegisters ([0, 1, 2, 30] : List (BitVec 5)) s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_, ?_⟩
    · rw [left.pointers.work, right.pointers.work, shared]
    · intro reg found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl | rfl
      · change s.readReg64 .x0 = t.readReg64 .x0
        rw [left.argument0 a rfl, right.argument0 a rfl, shared]
      · change s.readReg64 .x1 = t.readReg64 .x1
        rw [left.argument1 b rfl, right.argument1 b rfl, shared]
      · change s.readReg64 .x2 = t.readReg64 .x2
        rw [left.argument2 dst rfl, right.argument2 dst rfl, shared]
      · exact left.link.trans right.link.symm
  have observed := Crypto.BlsFpMul.ARM64.StandardPublic.public_trace pathL pathR sharedRegisters
  exact ⟨_, _, l, le_of_eq (pathL.event_count.trans stepCount), resultL, observed.symm ▸ resultR⟩

end Crypto.BlsG1Affine.ARM64
