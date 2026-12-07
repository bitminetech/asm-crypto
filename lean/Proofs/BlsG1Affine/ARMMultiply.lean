import Proofs.BlsFp2Square.ARMWindows
import Proofs.BlsG1Affine.ARMInverse
import Proofs.BlsFp2Inverse.ARMScalar

namespace Crypto.BlsG1Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (Operands TableReads frameAddress tableAddress offsets)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)

private def mulBase (base : Address) := childBase base arm64MultiplyDelta

private def multiplyAnchor (base : Address) :=
  mulBase base - BitVec.ofInt 64 Crypto.BlsFp2Inverse.arm64MulDelta

private theorem anchored_multiply (base : Address) :
    Crypto.BlsFp2Inverse.ARM64.operationAt .multiply (multiplyAnchor base) = mulBase base := by
  exact BitVec.sub_add_cancel _ _

private theorem table_reads {m : Arm64.Memory} {a : Address}
    (r : ∀ i : Fin 6, m.canRead (a + BitVec.ofNat 64 (i.val * 8)) 8 = true) : TableReads m a := by
  have first : m.canRead (a + 0#64) 8 = true := r 0
  rw [BitVec.add_zero] at first
  exact ⟨first, r 1, r 2, r 3, r 4, r 5⟩

private theorem operand_reads {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (a : Operand) (readable : a.buffer ≠ .output) :
    ∀ i : Fin 6, s.mem.canRead (a.address (layout c.cpu) + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
  intro i
  exact caller_region_read _ _ (a.valid (valid_layout c)) (ctx.readOperand c a readable)
    _ _ (by change _ ≤ 48; have := i.isLt; omega)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
private theorem multiply_operands {base : Address} (c : Invocation base) {s : State} {off}
    (dst left right : Operand) (entry : Entered base c.cpu s ⟨dst, .multiply left right⟩ off)
    (ctx : Context base c.cpu s) (writable : dst.buffer ≠ .input)
    (useLeft : left.buffer ≠ .output) (useRight : right.buffer ≠ .output)
    (canonical : reduced (read (layout c.cpu) s.mem right)) : Operands s := by
  let pool := Crypto.BlsFpInverse.ARM64.modulusArea (inverseBase base)
  let spill := childFrame s 32
  have frameOk := child_frame_valid c entry.pointers 32 (by decide) (by decide)
  have inChild (p : Address) (h : spill.Contains p) :=
    child_frame_inside c entry.pointers 32 (by decide) (by decide) p h
  have fits := valid_layout c
  have x0 := entry.argument0 dst rfl
  have x1 := entry.argument1 left rfl
  have x2 := entry.argument2 right rfl
  have poolAt : tableAddress s = pool.base := by
    unfold tableAddress pool Crypto.BlsFpInverse.ARM64.modulusArea Crypto.BlsFpMul.ARM64.modulusRegion
    rw [entry.pc]
    exact congrArg (· + BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset) (multiply_address base)
  have poolRead (off n : Nat) (bound : off + n ≤ 56) :
      s.mem.canRead (pool.base + BitVec.ofNat 64 off) n = true :=
    caller_region_read _ _ c.modulusValid (fun p h => ctx.read p (c.readConstants p (.inr (.inr h)))) _ _ bound
  have constants := constant_fields c ctx
  have scan : ∀ i : Fin 6, s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (i.val * 8)) 8 = true :=
    x2.symm ▸ operand_reads c ctx right useRight
  have disjoint (op : Operand) : spill.Disjoint (op.area (layout c.cpu)) :=
    fun p h => Operand.outsideChild fits h.2 (inChild p h.1)
  refine ⟨table_reads (x1.symm ▸ operand_reads c ctx left useLeft), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n present
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at present
    obtain rfl | rfl | rfl | rfl | rfl | rfl := present
    exacts [scan 0, scan 1, scan 2, scan 3, scan 4, scan 5]
  · change (readWords s.mem (s.readReg64 .x2)).value < Crypto.BlsFpNeg.modulus
    rw [x2]
    exact canonical
  · rw [poolAt]
    apply table_reads
    intro i
    exact poolRead _ _ (by have := i.isLt; omega)
  · rw [poolAt]
    exact poolRead 48 8 (by decide)
  · rw [poolAt]
    exact constants.2.2.2.trans c.inverseValue
  · rw [poolAt]
    exact constants.2.2.1.trans c.modulusValue
  · intro i
    rw [x0]
    exact caller_region_write _ _ (dst.valid fits) (ctx.writeOperand c dst writable) _ _
      (by change _ ≤ 48; have := i.isLt; omega)
  · unfold frameAddress
    rw [entry.pointers.work]
    change (c.cpu.sp - 240#64 - 32#64) &&& 15#64 = 0#64
    rw [BitVec.sub_sub]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ 272#64 (eq_of_beq c.alignedSP) (by decide)
  · intro i
    exact caller_region_read _ _ frameOk (fun p h => ctx.read p (c.readStack p (child_inside c p (inChild p h))))
      _ _ (by change _ ≤ 32; have := i.isLt; omega)
  · intro i
    exact caller_region_write _ _ frameOk (fun p h => ctx.write p (c.writeStack p (child_inside c p (inChild p h))))
      _ _ (by change _ ≤ 32; have := i.isLt; omega)
  · rw [x1]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ _ frameOk (left.valid fits) (disjoint left)
  · rw [x2]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ _ frameOk (right.valid fits) (disjoint right)
  · rw [poolAt]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ pool frameOk c.modulusValid (fun p h =>
      c.noConstantWrite p (.inr (child_inside c p (inChild p h.1))) (.inr (.inr h.2)))
  · rw [x0]
    exact Crypto.BlsFp2Square.ARM64.local_apart _ _ (dst.valid fits) frameOk (fun p h => disjoint dst p h.symm)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem multiply_run {base : Address} (c : Invocation base) {s : State} {off}
    (dst left right : Operand) (entry : Entered base c.cpu s ⟨dst, .multiply left right⟩ off)
    (ctx : Context base c.cpu s) (writable : dst.buffer ≠ .input)
    (useLeft : left.buffer ≠ .output) (useRight : right.buffer ≠ .output)
    (canonical : reduced (read (layout c.cpu) s.mem right)) :
    let out := runDecoded Crypto.BlsFpMul.ARM64.code s
    ∃ events, Replay (imageAt base .multiply) s Crypto.BlsFpMul.ARM64.code events out ∧
      ChildResult base c.cpu s out ⟨dst, .multiply left right⟩ events := by
  let out := runDecoded Crypto.BlsFpMul.ARM64.code s
  have x0 := entry.argument0 dst rfl
  have x1 := entry.argument1 left rfl
  have x2 := entry.argument2 right rfl
  have shaped : (Crypto.BlsFp2Mul.fieldRegion (s.readReg64 .x0)).Valid :=
    x0.symm ▸ dst.valid (valid_layout c)
  have pc : s.pc = Crypto.BlsFp2Inverse.ARM64.operationAt .multiply (multiplyAnchor base) := by
    rw [anchored_multiply]
    exact entry.pc
  have sameImage :
      Crypto.BlsFp2Inverse.ARM64.imageAt (multiplyAnchor base) .multiply = imageAt base .multiply := by
    change Crypto.BlsFpMul.ARM64.image (Crypto.BlsFp2Inverse.ARM64.operationAt .multiply (multiplyAnchor base)) = _
    rw [anchored_multiply]
    rfl
  obtain ⟨events, replay, _, ⟨result⟩⟩ := Crypto.BlsFp2Inverse.ARM64.mul_run pc
    (sameImage.symm ▸ ctx.loaded .multiply) entry.live
    (multiply_operands c dst left right entry ctx writable useLeft useRight canonical) shaped
  rw [sameImage] at replay
  have outside (p : Address) (frame : ¬(layout c.cpu).child.Contains p)
      (resultArea : ¬(dst.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    have dstArea : Crypto.BlsFp2Mul.fieldRegion (s.readReg64 .x0) = dst.area (layout c.cpu) := by
      rw [x0]
      rfl
    have written := result.stored.outside p (fun h => resultArea (dstArea ▸ h))
    have spill := child_frame_inside c entry.pointers 32 (by decide) (by decide)
    have delta := caller_outside_delta (childFrame s 32) (child_frame_valid c entry.pointers 32 (by decide) (by decide))
      p (fun h => frame (spill p h))
    exact written.trans (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 4 p delta)
  have platform : Crypto.AES128CTR.ARM64.RegisterFrame Crypto.BlsFp6Mul.ARM64.keepPlatform s out := by
    refine ⟨?_, result.kept.vectors, result.kept.fpsr, result.kept.threadPointer⟩
    intro r kept
    have classify : ∀ r : BitVec 5, Crypto.BlsFp6Mul.ARM64.keepPlatform r.toNat = true →
        r = 19#5 ∨ r = 20#5 ∨ r = 29#5 ∨ Crypto.BlsFp2Inverse.ARM64.keptRegister r.toNat = true := by decide +kernel
    rcases classify r kept with rfl | rfl | rfl | native
    · exact result.output
    · exact result.input
    · exact (decoded_register_frame (fun n => n == 29) Crypto.BlsFpMul.ARM64.code s
        (by decide +kernel)).regs _ rfl
    · exact result.kept.regs r native
  refine ⟨events, replay, ⟨replay_linked (routine := Image.multiply) replay
      (checkStraightLine_permitted Crypto.BlsFpMul.ARM64.image_decodes), ⟨?_, ?_⟩,
    outside, result.pc, result.live.trans entry.live, result.sp, platform⟩⟩
  · have value := result.realized_value
    rw [x0, x1, x2] at value
    exact value
  · exact fun op apart => read_kept (valid_layout c) apart.symm outside

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem multiply_pair {base : Address} (c d : Invocation base) {s t : State} {off}
    (dst a b : Operand) (left : Entered base c.cpu s ⟨dst, .multiply a b⟩ off)
    (right : Entered base d.cpu t ⟨dst, .multiply a b⟩ off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (writable : dst.buffer ≠ .input) (useA : a.buffer ≠ .output) (useB : b.buffer ≠ .output)
    (reducedL : reduced (read (layout c.cpu) s.mem b)) (reducedR : reduced (read (layout d.cpu) t.mem b))
    (shared : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ Crypto.BlsFpMul.ARM64.code.length ∧
      ChildResult base c.cpu s outL ⟨dst, .multiply a b⟩ events ∧
      ChildResult base d.cpu t outR ⟨dst, .multiply a b⟩ events := by
  obtain ⟨l, pathL, resultL⟩ := multiply_run c dst a b left ctxL writable useA useB reducedL
  obtain ⟨r, pathR, resultR⟩ := multiply_run d dst a b right ctxR writable useA useB reducedR
  have sharedRegisters : PublicRegisters ([0, 1, 2, 30] : List (BitVec 5)) s t := by
    refine ⟨left.pc.trans right.pc.symm, ?_, ?_⟩
    · rw [left.pointers.work, right.pointers.work, shared]
    · intro reg found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl | rfl
      · change s.readReg64 .x0 = t.readReg64 .x0
        rw [left.argument0 dst rfl, right.argument0 dst rfl, shared]
      · change s.readReg64 .x1 = t.readReg64 .x1
        rw [left.argument1 a rfl, right.argument1 a rfl, shared]
      · change s.readReg64 .x2 = t.readReg64 .x2
        rw [left.argument2 b rfl, right.argument2 b rfl, shared]
      · exact left.link.trans right.link.symm
  have observed := Crypto.BlsFpMul.ARM64.public_trace pathL pathR sharedRegisters
  exact ⟨_, _, l, le_of_eq pathL.event_count, resultL, observed.symm ▸ resultR⟩

end Crypto.BlsG1Affine.ARM64
