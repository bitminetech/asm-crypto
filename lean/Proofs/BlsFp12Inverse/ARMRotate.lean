import Proofs.BlsFp12Inverse.ARMBinary
import Proofs.BlsFp6MulV.ARMTrace
import Proofs.BlsFp2MulNr.ARMEqual

namespace Crypto.BlsFp12Inverse.ARM64.Rotate

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp6MulV.ARM64 hiding stack
open Crypto.BlsFp6Inverse.ARM64 (childBase register_frame_of_saved)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.BlsFp2MulNr.ARM64 (beforeSub subArgs subEntry sub_registers beforeAdd
  afterSub addArgs addEntry add_registers afterAdd)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private def Platform (s t : Arm64.State) : Prop :=
  t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18

private theorem branch_platform (s : Arm64.State) (delta : Word) :
    RegisterFrame BlsFp2MulNr.ARM64.saved s (runDecoded [.bl delta] s) := by
  change RegisterFrame BlsFp2MulNr.ARM64.saved s (Crypto.ChaCha20.ARM64.execute (.bl delta) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r allowed
  have safe : r ≠ 30#5 := by intro e; subst r; contradiction
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

private theorem child_platform (s : Arm64.State) : Platform s (Crypto.BlsFp2MulNr.ARM64.complete s) := by
  let keep := fun n : Nat => n == 18
  have restrict (a b : Arm64.State) (f : RegisterFrame BlsFp2MulNr.ARM64.saved a b) : RegisterFrame keep a b := by
    refine ⟨?_, f.vectors, f.fpsr, f.threadPointer⟩
    intro r allowed
    have eq : r.toNat = 18 := beq_iff_eq.mp allowed
    apply f.regs
    simp [BlsFp2MulNr.ARM64.saved, eq]
  have head : RegisterFrame keep s (subArgs s) := decoded_register_frame _ beforeSub s (by decide +kernel)
  have subJump : RegisterFrame BlsFp2MulNr.ARM64.saved (subArgs s) (subEntry s) := branch_platform _ _
  have sub := sub_registers (subEntry s)
  have args : RegisterFrame BlsFp2MulNr.ARM64.saved (afterSub s) (addArgs s) :=
    decoded_register_frame _ beforeAdd (afterSub s) (by decide +kernel)
  have addJump : RegisterFrame BlsFp2MulNr.ARM64.saved (addArgs s) (addEntry s) := branch_platform _ _
  have add := add_registers (addEntry s)
  have tail : RegisterFrame keep (afterAdd s) (Crypto.BlsFp2MulNr.ARM64.complete s) := by
    unfold Crypto.BlsFp2MulNr.ARM64.complete Crypto.BlsFp2MulNr.ARM64.afterCopy Crypto.BlsFp2MulNr.ARM64.atCopy
    rw [← Crypto.Poly1305.ARM64.run_append, ← Crypto.Poly1305.ARM64.run_append]
    exact decoded_register_frame _ _ _ (by decide +kernel)
  have preceding := head.trans (restrict _ _ (((subJump.trans sub).trans args).trans (addJump.trans add)))
  exact ⟨tail.vectors.trans preceding.vectors, tail.fpsr.trans preceding.fpsr,
    tail.threadPointer.trans preceding.threadPointer, (tail.regs 18#5 (by decide)).trans
      (preceding.regs 18#5 (by decide))⟩

private theorem serial_platform (s : Arm64.State) : Platform s (complete s) := by
  let keep := fun n : Nat => n == 18
  have front : RegisterFrame keep s (BlsFp6MulV.ARM64.arguments s) := decoded_register_frame _ prepare s (by decide +kernel)
  have jumped := branch_platform (BlsFp6MulV.ARM64.arguments s) (BitVec.ofInt 64 (BlsFp6MulV.arm64CalleeDelta - BlsFp6MulV.arm64CallOffset))
  have inner := child_platform (childEntry s)
  have tail : RegisterFrame keep (afterChild s) (complete s) := by
    rw [← complete_effect]
    exact decoded_register_frame _ suffix _ (by decide +kernel)
  refine ⟨tail.vectors.trans (inner.1.trans (jumped.vectors.trans front.vectors)),
    tail.fpsr.trans (inner.2.1.trans (jumped.fpsr.trans front.fpsr)),
    tail.threadPointer.trans (inner.2.2.1.trans (jumped.threadPointer.trans front.threadPointer)), ?_⟩
  exact (tail.regs 18#5 (by decide)).trans (inner.2.2.2.trans
    ((jumped.regs 18#5 (by decide)).trans (front.regs 18#5 (by decide))))


theorem stack_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (pointers : Pointers c.cpu s) (p : Word) :
    (BlsFp6MulV.ARM64.stack s).Contains p → (layout c.cpu).child.Contains p :=
  child_frame_inside c pointers 336 (by decide) (by decide) p

theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (d : Destination) (a : Operand)
    (here : Entered base c.cpu s ⟨d, .rotate a⟩ offset) (ctx : Context base c.cpu s)
    (can : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical) : Boundary s := by
  have src : input s = (layout c.cpu).address a.group a.index := here.argument1 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := here.argument0 (.target d) rfl
  have fixed : BlsFp6MulV.ARM64.pool s = ARM64.pool base := by
    have exactPC : s.pc = childBase base arm64RotateDelta := here.pc
    rw [BlsFp6MulV.ARM64.pool, exactPC]
    unfold BlsFp2MulNr.ARM64.pool ARM64.pool constants multiplyBase BlsFp6Mul.ARM64.constants
      BlsFp2Mul.ARM64.constants BlsFp2Mul.ARM64.wordRegion childBase slice
    simp only [BitVec.add_zero, BitVec.add_assoc]
    rfl
  have sub (p : Word) (hit : (BlsFp6MulV.ARM64.pool s).Contains p) : constantMember base p :=
    pool_inside c p (fixed ▸ hit)
  have child (p : Word) (hit : (BlsFp6MulV.ARM64.stack s).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (stack_inside c here.pointers p hit)
  have valid := valid_layout c
  have stackFit := child_frame_valid c here.pointers 336 (by decide) (by decide)
  refine {
    status := here.live
    stackAligned := work_aligned c here.pointers
    stackValid := stackFit
    inputValid := src.symm ▸ field_valid valid a.group a.index
    outputValid := dst.symm ▸ field_valid valid d.group d.index
    poolValid := fixed.symm ▸ pool_valid c
    shares := ?_
    stackInput := ?_
    stackOutput := ?_
    stackPool := fun p h => c.noConstantWrite p (.inr (child p h.1)) (sub p h.2)
    readStack := ?_
    writeStack := ?_
    readInput := ?_
    writeOutput := ?_
    readPool := ?_
    poolWords := fixed.symm ▸ pool_value c ctx
    canonical := src.symm ▸ can
  }
  · rw [dst, src]
    exact aliases _ valid d a
  · rw [src]
    exact fun p h => valid.childApart a.group p
      ⟨stack_inside c here.pointers p h.1, field_inside valid a.group a.index p h.2⟩
  · rw [dst]
    exact fun p h => valid.childApart d.group p
      ⟨stack_inside c here.pointers p h.1, field_inside valid d.group d.index p h.2⟩
  · intro off fits
    apply caller_region_read _ _ _ (fun p h => ctx.read p (c.readStack p (child p h))) _ _ fits
    exact stackFit
  · intro off fits
    apply caller_region_write _ _ _ (fun p h => ctx.write p (c.writeStack p (child p h))) _ _ fits
    exact stackFit
  · intro off fits
    rw [show (fullRegion (input s)).base = (layout c.cpu).address a.group a.index from src]
    exact caller_region_read _ _ (field_valid valid a.group a.index) (read_operand c ctx a) _ _ fits
  · intro off fits
    rw [show (fullRegion (output s)).base = (layout c.cpu).address d.group d.index from dst]
    exact caller_region_write _ _ (field_valid valid d.group d.index) (write_destination c ctx d) _ _ fits
  · intro off fits
    exact caller_region_read _ _ (fixed.symm ▸ pool_valid c)
      (fun p h => ctx.read p (c.readConstants p (sub p h))) _ _ fits


attribute [local irreducible] complete

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (d : Destination) (a : Operand)
    (here : Entered base c.cpu s ⟨d, .rotate a⟩ offset)
    (ctx : Context base c.cpu s) (can : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical) :
    ∃ trace : BlsFp6MulV.ARM64.Trace, Boundary s ∧ Route s.pc s trace ∧
      ChildResult base c.cpu s (complete s) ⟨d, .rotate a⟩ (trace.events s) := by
  let b := boundary c d a here ctx can
  have placed : BlsFp6MulV.ARM64.Loaded s.pc s := by
    rw [here.pc]
    exact ⟨fun img => ctx.loaded (.rotate img)⟩
  obtain ⟨trace, route⟩ := run s placed b
  have platform := serial_platform s
  have preserved : RegisterFrame (fun n => n == 18) s (complete s) := by
    refine ⟨?_, platform.1, platform.2.1, platform.2.2.1⟩
    intro r eligible
    have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp eligible)
    rw [eq]
    exact platform.2.2.2
  have path := route.path
  rw [here.pc] at path
  refine ⟨trace, b, route, ⟨embed_rotate path, ⟨?_, ?_⟩, route.abi.returns,
    route.abi.running, route.abi.sp, register_frame_of_saved preserved route.abi.saved⟩⟩
  · have src : input s = (layout c.cpu).address a.group a.index := here.argument1 (.source a) rfl
    have dst : output s = (layout c.cpu).address d.group d.index := here.argument0 (.target d) rfl
    change (readFp6 (complete s).mem ((layout c.cpu).address d.group d.index)).values = _
    rw [← dst, route.abi.memory, rotated_words s b route.child route.rotation]
    rw [src]
    change (BlsFp6MulV.rotate (readFp6 s.mem ((layout c.cpu).address a.group a.index))).values =
      fromFp6 (toFp6 (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p away outside
    have noStack : ¬(BlsFp6MulV.ARM64.stack s).Contains p := fun h => away (stack_inside c here.pointers p h)
    have dst_contains : (fullRegion (output s)).Contains p →
        (fullRegion ((layout c.cpu).address d.group d.index)).Contains p :=
      fun h => (show output s = (layout c.cpu).address d.group d.index from here.argument0 (.target d) rfl) ▸ h
    have noOutput : ¬(fullRegion (output s)).Contains p := fun h => outside (dst_contains h)
    rw [route.abi.memory, route.rotation.memory]
    exact (BlsFp6MulV.rotation_outside _ _ _ _ p b.outputValid noOutput).trans
      ((route.child.preserves _ (fun h => noStack (inner_inside s b _ h))
        (fun h => noStack (local_inside s b _ (local_region s ▸ h)))).trans
        (frame_outside s b _ (fun h => noStack (frame_inside s b _ h))))

end Crypto.BlsFp12Inverse.ARM64.Rotate
