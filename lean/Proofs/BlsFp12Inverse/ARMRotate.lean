import Proofs.BlsFp12Inverse.ARMBinary
import Proofs.BlsFp6MulVStandard.ARMAmbient
import Proofs.BlsFp2MulNr.ARMEqual

namespace Crypto.BlsFp12Inverse.ARM64.Rotate

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFp6MulVStandard.ARM64 hiding stack
open Crypto.BlsFp6Inverse.ARM64 (childBase register_frame_of_saved)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.HMACSHA256 (frame_base_end)

theorem stack_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (pointers : Pointers c.cpu s) (p : Word) :
    (BlsFp6MulVStandard.ARM64.stack s).Contains p → (layout c.cpu).child.Contains p :=
  child_frame_inside c pointers 240 (by decide) (by decide) p

theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (d : Destination) (a : Operand)
    (apart : a.apart d = true) (here : Entered base c.cpu s ⟨d, .rotate a⟩ offset) (ctx : Context base c.cpu s)
    (can : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical) : Boundary s := by
  have src : input s = (layout c.cpu).address a.group a.index := here.argument0 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := here.argument1 (.target d) rfl
  have fixed (hi) : BlsFp6MulVStandard.ARM64.pool s hi = ARM64.pool base (.rotate hi) := by
    unfold BlsFp6MulVStandard.ARM64.pool fp2Base
    rw [here.pc]
    rfl
  have sub (hi) (p : Word) (hit : (BlsFp6MulVStandard.ARM64.pool s hi).Contains p) : constantMember base p :=
    .inr (.inr ⟨.rotate hi, fixed hi ▸ hit⟩)
  have child (p : Word) (hit : (BlsFp6MulVStandard.ARM64.stack s).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (stack_inside c here.pointers p hit)
  have valid := valid_layout c
  have stackFit := child_frame_valid c here.pointers 240 (by decide) (by decide)
  refine {
    status := here.live
    stackAligned := work_aligned c here.pointers
    stackValid := stackFit
    inputValid := src.symm ▸ field_valid valid a.group a.index
    outputValid := dst.symm ▸ field_valid valid d.group d.index
    poolValid := fun hi => (fixed hi).symm ▸ c.validPool (.rotate hi)
    outputInput := ?_
    stackInput := ?_
    stackOutput := ?_
    stackPool := fun hi p h => c.noConstantWrite p (.inr (child p h.1)) (sub hi p h.2)
    readStack := ?_
    writeStack := ?_
    readInput := ?_
    writeOutput := ?_
    poolWords := fun hi => (fixed hi).symm ▸ ctx.modulus c (.rotate hi)
    canonical := src.symm ▸ can
  }
  · rw [dst, src]
    exact fun p h => apart_fields valid apart p ⟨h.2,h.1⟩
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

attribute [local irreducible] complete childFinish

theorem execution {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (d : Destination) (a : Operand)
    (apart : a.apart d = true) (here : Entered base c.cpu s ⟨d, .rotate a⟩ offset)
    (ctx : Context base c.cpu s) (can : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical) :
    ∃ (i : BlsFp6MulVStandard.ARM64.Invocation s), ∃ head tail child, Serial s i head tail child ∧
      ChildResult base c.cpu s (complete (childFinish s)) ⟨d, .rotate a⟩ (traceFor s head tail child) := by
  have src : input s = (layout c.cpu).address a.group a.index := here.argument0 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := here.argument1 (.target d) rfl
  have b := boundary c d a apart here ctx can
  have fits (p) (hit : (BlsFp6MulVStandard.ARM64.stack s).Contains p) :=
    child_inside c p (stack_inside c here.pointers p hit)
  have pc : s.pc = rotateBase base := here.pc
  have scal (hi : Bool) : BlsFp2MulNrStandard.ARM64.scalarRegion (fp2Base s) hi =
      codeArea base (.rotate (.fp2 (if hi then .add else .sub))) := by
    unfold fp2Base
    rw [pc]
    cases hi <;> rfl
  let i : BlsFp6MulVStandard.ARM64.Invocation s := {
    boundary := b
    stackNoWrap := by
      rw [here.pointers.work]
      have total := c.stackAvailable
      have endpoint := frame_base_end c.cpu.sp 672 (by unfold stackBytes at total; omega)
      change 240 ≤ (c.cpu.sp - 672#64).toNat
      unfold stackBytes at total
      omega
    codeAligned := by
      rw [pc]
      have aligned := aligned_child c arm64RotateDelta (by decide +kernel)
      change (childBase base arm64RotateDelta).toNat % 4 = 0
      omega
    inputAligned := by rw [src]; exact address_aligned c (.source a)
    outputAligned := by rw [dst]; exact address_aligned c (.target d)
    poolAligned := fun hi => by
      unfold BlsFp6MulVStandard.ARM64.pool fp2Base
      rw [pc]
      exact c.alignedPool (.rotate hi)
    childLoaded := by unfold fp2Base; rw [pc]; exact ctx.loaded (.rotate (.fp2 .wrapper))
    scalarLoaded := fun hi => by
      unfold fp2Base
      rw [pc]
      cases hi
      · exact ctx.loaded (.rotate (.fp2 .sub))
      · exact ctx.loaded (.rotate (.fp2 .add))
    childExtent := by unfold fp2Base; rw [pc]; exact c.validCode (.rotate (.fp2 .wrapper))
    scalarExtent := fun hi => (scal hi).symm ▸ c.validCode _
    stackWrapper := by
      unfold fp2Base
      rw [pc]
      exact fun p h => c.noCodeWrite p (.inr (fits p h.1)) ⟨.rotate (.fp2 .wrapper), h.2⟩
    stackScalar := fun hi p h => c.noCodeWrite p (.inr (fits p h.1))
      ⟨.rotate (.fp2 (if hi then .add else .sub)), scal hi ▸ h.2⟩
    readInput := by rw [src]; exact read_operand c ctx a
    readPool := fun hi => by
      unfold BlsFp6MulVStandard.ARM64.pool fp2Base
      rw [pc]
      exact fun p h => ctx.read p (c.readConstants p (.inr (.inr ⟨.rotate hi, h⟩)))
    readFrame := fun p h => ctx.read p (c.readStack p (fits p h))
    writeFrame := fun p h => ctx.write p (c.writeStack p (fits p h))
  }
  have loaded : (wrapper s.pc).CodeLoaded s.mem := by rw [pc]; exact ctx.loaded (.rotate .wrapper)
  obtain ⟨head, tail, child, route⟩ := serial s i loaded
  have path := route.full
  rw [pc] at path
  refine ⟨i, head, tail, child, route, ⟨embed_rotate path, ⟨?_, ?_⟩, route.abi.returns,
    route.abi.running, route.abi.sp, register_frame_of_saved (platform s i) route.abi.saved⟩⟩
  · change (readFp6 (complete (childFinish s)).mem ((layout c.cpu).address d.group d.index)).values = _
    rw [← dst, route.wordResult, src]
    change (BlsFp6MulV.rotate (readFp6 s.mem ((layout c.cpu).address a.group a.index))).values =
      fromFp6 (toFp6 (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p away outside
    have noStack : ¬(BlsFp6MulVStandard.ARM64.stack s).Contains p := fun h => away (stack_inside c here.pointers p h)
    have dst_contains : (fullRegion (output s)).Contains p →
        (fullRegion ((layout c.cpu).address d.group d.index)).Contains p :=
      fun h => (show output s = (layout c.cpu).address d.group d.index from here.argument1 (.target d) rfl) ▸ h
    have noOutput : ¬(fullRegion (output s)).Contains p := fun h => outside (dst_contains h)
    rw [route.abi.memory, route.rotated.memory]
    exact (BlsFp6MulV.rotation_outside _ _ _ _ p b.outputValid noOutput).trans
      ((route.childState.preserves _ (fun h => noStack (inner_inside s b _ h))
        (fun h => noStack (local_inside s b _ (local_region s ▸ h)))).trans
        (frame_outside s b _ (fun h => noStack (frame_inside s b _ h))))

end Crypto.BlsFp12Inverse.ARM64.Rotate
