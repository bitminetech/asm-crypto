import Proofs.BlsG1Add.ARMStandardAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_interleaving)
open Crypto.HMACSHA256.ARM64 (fetch_same_cells)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG1Mul.ARM64.Standard (add_scope_view add_view_permissions double_readPoint_view double_pointValue_view)
open Crypto.BlsG1Add.ARM64 (layout selectionIteration)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)

private theorem code_size (base : Word) (image : Image) :
    (image.program base).code.length ≤ (imageRegion base image).bytes := by
  have length : (image.program base).code = (image.program 0#64).code := by
    cases image <;> simp only [Image.program, program, Crypto.Poly1305.ARM64.routineImage,
      Crypto.BlsG1Add.ARM64.selectProgram, BlsFpAdd.ARM64.Standard.program, BlsFpSub.ARM64.Standard.program,
      BlsFpMul.ARM64.StandardPublic.program, HMACSHA256.ARM64.programAt]
  have bytes : (imageRegion base image).bytes = (imageRegion 0#64 image).bytes := by
    cases image <;> simp only [imageRegion, BlsFpAdd.ARM64.Standard.imageRegion,
      BlsFpSub.ARM64.Standard.imageRegion, BlsFpMul.ARM64.StandardCall.imageRegion]
  rw [length, bytes]
  cases image <;> decide +kernel

noncomputable def withinCall {base : Word} (c : Call base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu, pc := c.pc, live := c.live, code := ?_,
    codeValid := c.codeValid, poolValid := c.poolValid, stackValid := c.stackValid, oneValid := c.oneValid,
    sourceValid := c.sourceValid, outputValid := c.outputValid, aliases := fun second => .inr (c.disjoint second),
    stackSource := c.stackSource, stackOutput := c.stackOutput, stackPool := c.stackPool, stackOne := c.stackOne, outOne := c.outOne,
    stackCode := c.stackCode, outPool := c.outPool, outCode := c.outCode, readSource := ?_,
    readPool := ?_, readOne := ?_, readStack := ?_, writeStack := ?_, writeOutput := ?_, aligned := c.aligned,
    alignedReturn := c.alignedReturn, alignedSource := c.alignedSource, alignedOutput := c.alignedOutput,
    canonical := ?_, modulusMatches := ?_, oneMatches := ?_, inverseMatches := ?_, permissions := add_view_permissions base c.cpu }
  · intro image
    apply code_view (c.code image)
    intro i hi
    refine .inl (.inl ⟨image, ?_⟩)
    have address : (image.program base).base = (imageRegion base image).base := by cases image <;> rfl
    rw [address]
    exact caller_region_contains_offset _ (c.codeValid image) i (lt_of_lt_of_le hi (code_size base image))
  · intro side p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr ⟨⟨side,hit⟩, fun h => c.disjoint side p ⟨h,hit⟩⟩)))) (c.readSource side p hit)
  · intro op p hit
    exact restrict_byte_read (.inl (.inr (.inl ⟨op,hit⟩))) (c.readPool op p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inl hit)))) (c.readOne p hit)
  · intro p hit
    exact restrict_byte_read (.inr (.inr hit)) (c.readStack p hit)
  · intro p hit
    exact restrict_byte_write (.inr hit) (c.writeStack p hit)
  · intro p hit
    exact restrict_byte_write (.inl hit) (c.writeOutput p hit)
  · intro side i
    simpa only [inputValue, Crypto.BlsFp2Mul.fieldValue, readWords, view_mem, restricted_read64] using c.canonical side i
  · intro op
    simpa only [readWords, view_mem, restricted_read64] using c.modulusMatches op
  · simpa only [readWords, view_mem, restricted_read64] using c.oneMatches
  · simpa only [view_mem, restricted_read64] using c.inverseMatches


variable {base : Word} {c d : Call base} {s t : Arm64.State} {es fs : List InstructionObservation}

def cost := stepsBound

structure Run (c : Call base) (es : List InstructionObservation) (t : Arm64.State) : Prop where
  path : FamilyPath base c.cpu es t
  transcript : ∃ j, SerialTranscript base (withinCall c).cpu j es
  value : pointValue t.mem (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  caller : ReturnFacts c.cpu t
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    t.mem.cells p = c.cpu.mem.cells p

theorem Run.length (h : Run c es t) : es.length = cost := by
  obtain ⟨_,tr⟩ := h.transcript
  exact serial_count tr

theorem Run.public (h : Run c es s) (g : Run d fs t) (same : SamePublic c.cpu d.cpu) : es = fs := by
  obtain ⟨_,tr⟩ := h.transcript
  obtain ⟨_,tr'⟩ := g.transcript
  have sameInputs : SamePublic (withinCall c).cpu (withinCall d).cpu :=
    ⟨same.first,same.second,same.dst,same.stack,same.link⟩
  exact serial_public (withinCall c) (withinCall d) sameInputs tr tr'

theorem run (c : Call base) : ∃ t es, Run c es t := by
  let small := withinCall c
  obtain ⟨smallOut,events,path,transcript,result⟩ := serial small
  obtain ⟨serialOut,serialPath,endpoint,frame⟩ :=
    restore_linked_path path c.cpu (show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl)
  have fullValue := result.value
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at fullValue
  have value : pointValue serialOut.mem (layout c.cpu).destination =
      reference (firstPoint c.cpu) (secondPoint c.cpu) := by
    simpa only [layout, firstPoint, secondPoint, view_mem, view_reg, view_sp,
      double_readPoint_view, double_pointValue_view] using fullValue
  have caller := result.caller
  rw [show small.cpu = view (scopeAt base c.cpu) c.cpu from rfl, endpoint] at caller
  exact ⟨serialOut,events,serialPath,⟨smallOut,transcript⟩,value,
    ⟨caller.returns,caller.stack,caller.live,fun i => caller.saved i⟩,
    fun p hs ho => frame p (fun hit => hit.elim ho hs)⟩

#print axioms run
#print axioms Run.public
end Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft
