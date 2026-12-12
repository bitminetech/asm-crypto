import Proofs.BlsKeyValidatePoint.ARMParserLaunch
import Proofs.BlsKeyValidatePoint.Reference
import Proofs.BlsG1Uncompress.ARMAmbientPaths

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_pc view_live)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes inputBytes_view pointBytes readWords_view)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure ParserFinished (origin entry out : State) (resume : Address) : Prop where
  status : out.readReg64 .x0 = BlsG1Uncompress.status (inputBytes origin)
  returned : out.pc = resume
  stack : out.sp = entry.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)
  live : out.status = .Running
  point : ∀ p, BlsG1Uncompress.reference (inputBytes origin) = some p →
    BlsG1Double.readPoint out.mem (entry.readReg64 .x1) = p
  frame : ∀ p, ¬ (BlsG1Uncompress.ARM64.frame entry).Contains p →
    ¬ (BlsG1Uncompress.ARM64.output entry).Contains p → out.mem.cells p = entry.mem.cells p

private theorem parser_result {base : Address} {origin : State} {entry : ParserInvocation (parserBase base)}
    (start : ParserStarted origin entry) {small full : State}
    (seen : small = view (BlsG1Uncompress.ARM64.scope (parserBase base) entry.cpu) full)
    (result : BlsG1Uncompress.ARM64.SerialResult (BlsG1Uncompress.ARM64.ambientInvocation entry.toAmbient) small)
    (frame : ∀ p, ¬ (BlsG1Uncompress.ARM64.scope (parserBase base) entry.cpu).exclusive p →
      full.mem.cells p = entry.cpu.mem.cells p) :
    ParserFinished origin entry.cpu full (base + 48#64) := by
  rw [seen] at result
  have input : inputBytes (BlsG1Uncompress.ARM64.ambientInvocation entry.toAmbient).cpu = inputBytes origin := by
    simpa only [BlsG1Uncompress.ARM64.ambientInvocation, inputBytes_view] using start.encoding
  refine ⟨?_, ?_, result.stack, ?_, result.live, ?_, ?_⟩
  · simpa only [input, view_reg] using result.status
  · simpa only [view_pc, BlsG1Uncompress.ARM64.ambientInvocation, view_reg, BlsG1Uncompress.ARM64.ImageInvocation.toAmbient,
      start.link] using result.returned
  · intro i
    exact result.saved i
  · intro p expect
    have found := result.resultPoint p (by rw [input]; exact expect)
    simpa only [pointBytes, BlsG1Double.readPoint, BlsG1Uncompress.ARM64.ambientInvocation,
      BlsG1Uncompress.ARM64.ImageInvocation.toAmbient, BlsG1Uncompress.ARM64.output, view_reg, view_mem,
      readWords_view] using found
  · intro p aux point
    exact frame p (fun held => held.elim point aux)

theorem paired_parser {base : Address} {a b : State}
    {entryA entryB : ParserInvocation (parserBase base)}
    (startA : ParserStarted a entryA) (startB : ParserStarted b entryB)
    (stack : a.sp = b.sp) (input : a.readReg64 .x0 = b.readReg64 .x0) (encoding : inputBytes a = inputBytes b) :
    ∃ outA outB events, events.length ≤ BlsG1Uncompress.ARM64.pairedBound ∧
      LinkedExecution (imageAt base) entryA.cpu events outA ∧
      LinkedExecution (imageAt base) entryB.cpu events outB ∧
      ParserFinished a entryA.cpu outA (base + 48#64) ∧
      ParserFinished b entryB.cpu outB (base + 48#64) := by
  have same : BlsG1Uncompress.ARM64.SamePublic entryA.cpu entryB.cpu := by
    have frames : entryA.cpu.sp = entryB.cpu.sp := by rw [startA.stack, startB.stack, stack]
    refine ⟨frames, ?_, ?_, startA.link.trans startB.link.symm, ?_⟩
    · change entryA.cpu.readReg64 .x0 = entryB.cpu.readReg64 .x0
      rw [startA.source, startB.source, input]
    · change entryA.cpu.readReg64 .x1 = entryB.cpu.readReg64 .x1
      rw [startA.result, startB.result, frames]
    · rw [startA.encoding, startB.encoding, encoding]
  obtain ⟨_, _, outA, outB, events, bounded, left, right, _, _, leftView, rightView,
    leftResult, rightResult, _, _, leftFrame, rightFrame⟩ :=
    BlsG1Uncompress.ARM64.ambient_pair_paths entryA.toAmbient entryB.toAmbient same
  exact ⟨outA, outB, events, bounded, embed_parser left, embed_parser right,
    parser_result startA leftView leftResult leftFrame, parser_result startB rightView rightResult rightFrame⟩

/-- Decompression supplies the data invariant required by the subgroup oracle. -/
theorem parser_point_valid {origin entry out : State} {resume : Address}
    (finished : ParserFinished origin entry out resume) {p : BlsG1Neg.Point}
    (accepted : BlsG1Uncompress.reference (inputBytes origin) = some p) :
    BlsG1Neg.Valid (BlsG1Double.readPoint out.mem (entry.readReg64 .x1)) ∧
      BlsG1Double.onCurve (BlsG1Double.decode (BlsG1Double.readPoint out.mem (entry.readReg64 .x1))) := by
  rw [finished.point p accepted]
  exact BlsG1Decode.uncompress_point_valid accepted

end Crypto.BlsKeyValidatePoint.ARM64
