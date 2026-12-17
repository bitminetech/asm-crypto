import Proofs.BlsG1Add.RISCVStandardAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft
open Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_add_path add_scope_view add_value_restored)

noncomputable def withinCall {base : Addr} (c : Call base) : Invocation base :=
  Crypto.BlsG1Add.Standard.RISCV64.clipped {
    cpu := c.cpu, pc := c.pc, placed := c.placed,
    sourceValid := c.sourceValid, outputValid := c.outputValid, stackValid := c.stackValid,
    poolValid := c.poolValid, oneValid := c.oneValid, codeValid := c.codeValid, stackSource := c.stackSource,
    stackOutput := c.stackOutput, stackPool := c.stackPool, stackCode := c.stackCode,
    outPool := c.outPool, outOne := c.outOne, stackOne := c.stackOne, outCode := c.outCode, aliases := fun side => .inr (c.disjoint side),
    readSource := c.readSource, readStack := c.readStack, readPool := c.readPool, readOne := c.readOne,
    writeStack := c.writeStack, writeOutput := c.writeOutput, stackAligned := c.stackAligned,
    returnAligned := c.returnAligned, sourceAligned := c.sourceAligned, outputAligned := c.outputAligned,
    canonical := c.canonical, oneMatches := c.oneMatches, modulusMatches := c.modulusMatches, inverseMatches := c.inverseMatches }

private theorem same_base {s t first last : CPU} {events : List (List Access)}
    (same : s.pc = t.pc) (path : Path s first events last) : Path t first events last := by
  induction path with
  | nil curr => exact .nil curr
  | segment image front _ ih =>
    have address : image.addr s = image.addr t := by cases image <;> simp [Image.addr,same]
    rw [address] at front
    exact .segment image front ih


variable {base : Addr} {c d : Call base} {s t : CPU} {es fs : List (List Access)}

def cost := traceBound

structure Run (c : Call base) (es : List (List Access)) (t : CPU) : Prop where
  path : Path c.cpu c.cpu es t
  transcript : ∃ j, Transcript (withinCall c) j es
  value : pointValue t.mem (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  caller : ReturnFacts c.cpu t
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    t.mem.cells p = c.cpu.mem.cells p

theorem Run.length (h : Run c es t) : es.length = cost := by
  obtain ⟨_,tr⟩ := h.transcript
  exact transcript_count tr

theorem Run.public (h : Run c es s) (g : Run d fs t) (same : SamePublic c.cpu d.cpu) : es = fs := by
  obtain ⟨_,tr⟩ := h.transcript
  obtain ⟨_,tr'⟩ := g.transcript
  have sameInputs : SamePublic (withinCall c).cpu (withinCall d).cpu :=
    ⟨same.pc,same.sp,same.first,same.second,same.result,same.link⟩
  exact serial_public (withinCall c) (withinCall d) sameInputs tr tr'

theorem run (c : Call base) : ∃ t es, Run c es t := by
  let small := withinCall c
  have clippedState : small.cpu = view (scopeAt c.cpu) c.cpu := rfl
  obtain ⟨smallOut,events,path,trace,result⟩ := serial small
  obtain ⟨serialOut,restored,endpoint,frame⟩ := restore_add_path path c.cpu clippedState
  have serialPath : Path c.cpu c.cpu events serialOut := same_base (s := small.cpu) (t := c.cpu) rfl restored
  have value := add_value_restored c.cpu serialOut smallOut small (scopeAt c.cpu) clippedState endpoint result
  have caller := result.caller
  rw [clippedState,endpoint] at caller
  exact ⟨serialOut,events,serialPath,⟨smallOut,trace⟩,value,
    ⟨caller.pc,caller.sp,fun i => caller.saved i⟩,fun p hs ho => frame p (fun hit => hit.elim ho hs)⟩

#print axioms run
#print axioms Run.public
end Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft
