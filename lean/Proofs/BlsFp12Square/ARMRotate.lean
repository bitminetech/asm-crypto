import Proofs.BlsFp12Square.ARMBinary
import Proofs.BlsFp6MulV.ARMTrace
import Proofs.BlsFp2MulNr.ARMEqual

namespace Crypto.BlsFp12Square.ARM64.Rotate

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp6MulV.ARM64 hiding stack
open Crypto.BlsFp2MulNr.ARM64 (saved beforeSub subArgs subEntry sub_registers beforeAdd
  afterSub addArgs addEntry add_registers afterAdd)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private def Platform (s t : Arm64.State) : Prop :=
  t.vregs = s.vregs ∧ t.fpsr = s.fpsr ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.readReg64 .x18 = s.readReg64 .x18

private theorem branch_platform (s : Arm64.State) (delta : Word) :
    RegisterFrame saved s (runDecoded [.bl delta] s) := by
  change RegisterFrame saved s (Crypto.ChaCha20.ARM64.execute (.bl delta) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r allowed
  have safe : r ≠ 30#5 := by intro e; subst r; contradiction
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

private theorem child_platform (s : Arm64.State) : Platform s (Crypto.BlsFp2MulNr.ARM64.complete s) := by
  let keep := fun n : Nat => n == 18
  have restrict (a b : Arm64.State) (f : RegisterFrame saved a b) : RegisterFrame keep a b := by
    refine ⟨?_, f.vectors, f.fpsr, f.threadPointer⟩
    intro r allowed
    have eq : r.toNat = 18 := beq_iff_eq.mp allowed
    apply f.regs
    simp [saved, eq]
  have head : RegisterFrame keep s (subArgs s) := decoded_register_frame _ beforeSub s (by decide +kernel)
  have subJump : RegisterFrame saved (subArgs s) (subEntry s) := branch_platform _ _
  have sub := sub_registers (subEntry s)
  have args : RegisterFrame saved (afterSub s) (addArgs s) :=
    decoded_register_frame _ beforeAdd (afterSub s) (by decide +kernel)
  have addJump : RegisterFrame saved (addArgs s) (addEntry s) := branch_platform _ _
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


theorem stack_slice {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).scratch) : BlsFp6MulV.ARM64.stack s = slice (layout c.cpu).child 912 336 := by
  change (⟨s.sp - 336#64, 336⟩ : Region) = ⟨c.cpu.sp - 2208#64 + 0#64 + 912#64, 336⟩
  rw [sp]
  congr 1
  change c.cpu.sp - 960#64 - 336#64 = _
  bv_omega

theorem stack_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).scratch) (p : Word) : (BlsFp6MulV.ARM64.stack s).Contains p → (layout c.cpu).child.Contains p := by
  rw [stack_slice c sp]
  exact slice_inside _ _ _ (child_valid c) (by change 912 + 336 ≤ 1248; decide) (by decide) p

theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} (i : Fin 3) (a : Operand)
    (here : Located base c.cpu s ⟨.scratch i, .rotate a⟩) (ctx : Context base c.cpu s)
    (can : (readFp6 s.mem (a.address (layout c.cpu))).canonical) : Boundary s := by
  have src : input s = a.address (layout c.cpu) := here.first
  have dst : output s = workAt (layout c.cpu) i := here.output
  have fixed : pool s = slice (constants base) 0 48 := by
    have exactPC : s.pc = base + BitVec.ofInt 64 arm64RotateDelta := here.pc
    rw [BlsFp6MulV.ARM64.pool, exactPC]
    simp only [BlsFp2MulNr.ARM64.pool, constants, BlsFp6Mul.ARM64.constants, BlsFp2Mul.ARM64.constants,
      BlsFp2Mul.ARM64.wordRegion, slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have sub (p : Word) (hit : (pool s).Contains p) : (constants base).Contains p :=
    slice_inside _ _ _ c.constantsValid (by change 48 ≤ 56; decide) (by decide) p (fixed ▸ hit)
  have child (p : Word) (hit : (BlsFp6MulV.ARM64.stack s).Contains p) : (Crypto.BlsFp12Square.ARM64.stack c.cpu).Contains p :=
    child_inside c p (stack_inside c here.stack p hit)
  refine {
    status := here.live
    stackAligned := ?_
    stackValid := ?_
    inputValid := src.symm ▸ operand_valid (layout_valid c) a
    outputValid := dst.symm ▸ work_valid (layout_valid c) i
    poolValid := fixed.symm ▸ pool_valid c
    shares := ?_
    stackInput := ?_
    stackOutput := ?_
    stackPool := fun p h => c.stackConstants p ⟨child p h.1, sub p h.2⟩
    readStack := ?_
    writeStack := ?_
    readInput := ?_
    writeOutput := ?_
    readPool := ?_
    poolWords := fixed.symm ▸ pool_value ctx
    canonical := src.symm ▸ can
  }
  · change (s.sp &&& 15#64 == 0#64) = true
    rw [here.stack]
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change _ &&& (2^4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact c.workAligned
  · rw [stack_slice c here.stack]
    exact slice_valid _ _ _ (child_valid c) (by change 912 + 336 ≤ 1248; decide) (by decide)
  · rw [dst, src]
    exact scratch_alias c i a
  · rw [src]
    exact fun p h => child_separate c a p ⟨stack_inside c here.stack p h.1, h.2⟩
  · rw [dst]
    exact fun p h => child_separate c (.scratch i) p ⟨stack_inside c here.stack p h.1, h.2⟩
  · intro off fits
    apply caller_region_read _ _ _ (fun p h => ctx.readable p 1 (c.readStack p (child p h))) _ _ fits
    rw [stack_slice c here.stack]
    exact slice_valid _ _ _ (child_valid c) (by change 912 + 336 ≤ 1248; decide) (by decide)
  · intro off fits
    apply caller_region_write _ _ _ (fun p h => write_ok ctx p 1 (c.writeStack p (child p h))) _ _ fits
    rw [stack_slice c here.stack]
    exact slice_valid _ _ _ (child_valid c) (by change 912 + 336 ≤ 1248; decide) (by decide)
  · intro off fits
    rw [show (fullRegion (input s)).base = a.address (layout c.cpu) from src]
    exact caller_region_read _ _ (operand_valid (layout_valid c) a) (area_read c ctx a) _ _ fits
  · intro off fits
    rw [show (fullRegion (output s)).base = workAt (layout c.cpu) i from dst]
    exact caller_region_write _ _ (work_valid (layout_valid c) i) (area_write c ctx (.scratch i)) _ _ fits
  · intro off fits
    exact caller_region_read _ _ (fixed.symm ▸ pool_valid c)
      (fun p h => ctx.readable p 1 (c.readConstants p (sub p h))) _ _ fits


attribute [local irreducible] complete

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State} (i : Fin 3) (a : Operand)
    (here : Located base c.cpu s ⟨.scratch i, .rotate a⟩) (loaded : Crypto.BlsFp12Square.ARM64.Loaded base s)
    (ctx : Context base c.cpu s) (can : (readFp6 s.mem (a.address (layout c.cpu))).canonical) :
    ∃ trace : BlsFp6MulV.ARM64.Trace, Boundary s ∧ Route s.pc s trace ∧
      Crypto.BlsFp12Square.ARM64.LinkedExecution base s (trace.events s) (complete s) ∧
      ChildResult c.cpu s (complete s) ⟨.scratch i, .rotate a⟩ := by
  let b := boundary c i a here ctx can
  have placed : BlsFp6MulV.ARM64.Loaded s.pc s := by
    rw [here.pc]
    exact ⟨fun img => loaded.images (.rotation img)⟩
  obtain ⟨trace, route⟩ := run s placed b
  have platform := serial_platform s
  refine ⟨trace, b, route, lift_rotate here.pc route.path, ⟨⟨?_, ?_⟩, route.abi.returns,
    route.abi.sp, route.abi.running, route.abi.saved 2, route.abi.saved 3, route.abi.saved 4,
    platform.2.2.2, platform.1, platform.2.1, platform.2.2.1⟩⟩
  · have src : input s = a.address (layout c.cpu) := here.first
    have dst : output s = workAt (layout c.cpu) i := here.output
    change (readFp6 (complete s).mem (workAt (layout c.cpu) i)).values = _
    rw [← dst, route.abi.memory, rotated_words s b route.child route.rotation]
    rw [src]
    change (BlsFp6MulV.rotate (readFp6 s.mem (a.address (layout c.cpu)))).values =
      fromFp6 (toFp6 (readFp6 s.mem (a.address (layout c.cpu))).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p away outside
    have noStack : ¬(BlsFp6MulV.ARM64.stack s).Contains p := fun h => away (stack_inside c here.stack p h)
    have dst_contains : (fullRegion (output s)).Contains p →
        (fullRegion (workAt (layout c.cpu) i)).Contains p :=
      fun h => (show output s = workAt (layout c.cpu) i from here.output) ▸ h
    have noOutput : ¬(fullRegion (output s)).Contains p := fun h => outside (dst_contains h)
    rw [route.abi.memory, route.rotation.memory]
    exact (BlsFp6MulV.rotation_outside _ _ _ _ p b.outputValid noOutput).trans
      ((route.child.preserves _ (fun h => noStack (inner_inside s b _ h))
        (fun h => noStack (local_inside s b _ (local_region s ▸ h)))).trans
        (frame_outside s b _ (fun h => noStack (frame_inside s b _ h))))

end Crypto.BlsFp12Square.ARM64.Rotate
