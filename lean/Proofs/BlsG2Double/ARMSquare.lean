import Proofs.BlsG2Double.ARMWindows
import Proofs.BlsG2Double.Representation
import Proofs.BlsFp2Square.ARMComplete

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG1Double (Operand)
open Crypto.BlsFp2Mul (pairRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private theorem square_image (base : Word) (image : BlsFp2Square.ARM64.Image) :
    imageRegion base (Image.ofSquare image) = BlsFp2Square.ARM64.imageRegion (squareBase base) image := by
  cases image <;> rfl

private theorem square_program (base : Word) (image : BlsFp2Square.ARM64.Image) :
    image.program (squareBase base) = (Image.ofSquare image).program base := by
  cases image <;> rfl

private theorem square_pool (base : Word) :
    BlsFp2Square.ARM64.constants (squareBase base) = constantPool base := by
  simp only [BlsFp2Square.ARM64.constants, BlsFpMul.ARM64.modulusRegion, squareBase, constantPool,
    BlsFp2Mul.ARM64.constants, BlsFp2Mul.ARM64.wordRegion, BitVec.add_assoc]
  rfl

private theorem square_stack {base : Word} (c : Invocation base) {s : Arm64.State}
    (atWork : s.sp = (layout c.cpu).work) :
    BlsFp2Square.ARM64.stack s = slice ((layout c.cpu).spill) 64 320 := by
  unfold BlsFp2Square.ARM64.stack
  rw [atWork]
  have addr : c.cpu.sp - 1056#64 - 320#64 = c.cpu.sp - 1440#64 + 64#64 := by bv_omega
  simp only [layout, slice, addr]

private theorem square_inside {base : Word} (c : Invocation base) {s : Arm64.State}
    (atWork : s.sp = (layout c.cpu).work) (p : Word) :
    (BlsFp2Square.ARM64.stack s).Contains p → ((layout c.cpu).spill).Contains p := by
  rw [square_stack c atWork]
  exact slice_inside _ _ _ (spill_valid c) (by change 384 ≤ 384; decide) (by decide) p

def square_inputs {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 10) (a : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.mul, i, a, a⟩ s)
    (canonical : reduced (operandValue (layout c.cpu) s.mem a)) :
    BlsFp2Square.ARM64.LocalInvocation (squareBase base) := by
  have inputArea : pairRegion (BlsFp2Square.ARM64.layout s).input = operandRegion (layout c.cpu) a := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [go.left]
    cases a <;> rfl
  have outputArea : pairRegion (BlsFp2Square.ARM64.layout s).output = workSlot (layout c.cpu) i := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [go.output]
    rfl
  have atWork : s.sp = c.cpu.sp - 1056#64 := go.pointers.work
  have sp : s.sp &&& 15#64 = 0#64 := by
    rw [atWork]
    exact aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide)
  refine {
    cpu := s
    pc := by simpa only [callee, if_pos rfl, Callee.delta, squareBase] using go.pc
    live := go.running
    map := fun image => by rw [square_program]; exact placed _
    codesValid := fun image => by rw [← square_image]; exact c.codeValid _
    inputValid := inputArea.symm ▸ operand_valid c a
    outputValid := outputArea.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := by
      rw [square_stack c go.pointers.work]
      exact slice_valid _ _ _ (spill_valid c) (by change 384 ≤ 384; decide) (by decide)
    poolValid := by rw [square_pool]; exact c.poolValid
    stackInput := by
      rw [inputArea]
      exact fun p hit => operand_spill c a p ⟨square_inside c go.pointers.work p hit.1, hit.2⟩
    stackOutput := by
      rw [outputArea]
      exact fun p hit => operand_spill c (.temporary i) p ⟨square_inside c go.pointers.work p hit.1, hit.2⟩
    stackCode := fun image p hit => c.stackCode (Image.ofSquare image) p
      ⟨spill_inside c p (square_inside c go.pointers.work p hit.1), square_image base image ▸ hit.2⟩
    outputCode := fun image => by rw [outputArea, ← square_image]; exact result_code c i _
    stackPool := by
      rw [square_pool]
      exact fun p hit => c.stackPool p ⟨spill_inside c p (square_inside c go.pointers.work p hit.1), hit.2⟩
    outputPool := by rw [outputArea, square_pool]; exact result_constants c i
    shares := by
      change (pairRegion (BlsFp2Square.ARM64.layout s).output).base =
        (pairRegion (BlsFp2Square.ARM64.layout s).input).base ∨ _
      rw [outputArea, inputArea]
      exact area_alias c i a
    readInput := by rw [inputArea]; exact area_read c ctx a
    writeOutput := by rw [outputArea]; exact area_write c ctx i
    readStack := fun p h => ctx.readable p 1 (c.readStack p (spill_inside c p (square_inside c go.pointers.work p h)))
    writeStack := fun p h => ctx.writable p 1 (c.writeStack p (spill_inside c p (square_inside c go.pointers.work p h)))
    readPool := by rw [square_pool]; exact fun p h => ctx.readable p 1 (c.readPool p h)
    inputCanonical := by
      change reduced (Crypto.BlsFp6Neg.readFp2 s.mem (s.readReg64 .x1)).values
      rw [go.left]
      exact canonical
    modulus := by rw [square_pool]; exact ctx.modulus
    inverse := by rw [square_pool]; exact ctx.inverse
    spAligned := beq_iff_eq.mpr sp
    saveAligned := aligned_sub _ _ sp (by decide)
    leafAligned := aligned_sub _ _ sp (by decide)
    returnAligned := go.link
    inputAligned := by
      change (pairRegion (BlsFp2Square.ARM64.layout s).input).base.toNat % 8 = 0
      rw [inputArea]
      exact area_aligned c a
    outputAligned := by
      change (pairRegion (BlsFp2Square.ARM64.layout s).output).base.toNat % 8 = 0
      rw [outputArea]
      exact area_aligned c (.temporary i)
  }

theorem square_execution {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 10) (a : Operand) (placed : ImagesLoaded base s) (ctx : Context base c.cpu s)
    (go : AtChild base (layout c.cpu) ⟨.mul, i, a, a⟩ s)
    (canonical : reduced (operandValue (layout c.cpu) s.mem a)) :
    let out := BlsFp2Square.ARM64.complete s
    ∃ events, LinkedExecution base s events out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, a⟩ s.mem out.mem ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ Pointers (layout c.cpu) out ∧
      BlsFp2Square.ARM64.CallRun (squareBase base) s events := by
  let child := square_inputs c i a placed ctx go canonical
  let out := BlsFp2Square.ARM64.complete s
  obtain ⟨events, run, facts, route, frame⟩ := BlsFp2Square.ARM64.full_run child
  have left : (BlsFp2Square.ARM64.layout s).input = (operandRegion (layout c.cpu) a).base := go.left
  have dest : (BlsFp2Square.ARM64.layout s).output = (workSlot (layout c.cpu) i).base := go.output
  have pts : Pointers (layout c.cpu) out :=
    ⟨(facts.saved 3).trans go.pointers.src, (facts.saved 2).trans go.pointers.dst,
      facts.stack.trans go.pointers.work⟩
  refine ⟨events, lift_square run, ⟨?_, ?_⟩, facts.returns, facts.live, pts, route⟩
  · have h := facts.value
    change (Crypto.BlsFp6Neg.readFp2 out.mem (BlsFp2Square.ARM64.layout s).output).values =
      BlsFp2Square.reference (Crypto.BlsFp6Neg.readFp2 s.mem (BlsFp2Square.ARM64.layout s).input).bytes at h
    rw [dest, left, ← square_reference, bytes_value] at h
    exact h
  · intro p spill work
    apply frame p
    rintro (hit | hit)
    · apply work
      change (pairRegion (BlsFp2Square.ARM64.layout s).output).Contains p at hit
      rw [pairRegion, dest] at hit
      exact hit
    · exact spill (square_inside c go.pointers.work p hit)

end Crypto.BlsG2Double.ARM64
