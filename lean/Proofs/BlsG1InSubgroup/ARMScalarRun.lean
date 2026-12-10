import Proofs.BlsG1InSubgroup.ARMLinked
import Proofs.BlsG1Mul.ARMStandardFunctionalTrace
import Proofs.BlsG1Mul.ARMStandardView

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (decode onCurve pointValue readPoint coordinates)
open EthLib.Cryptography.Bls (G1 blsX)
open Crypto.BlsG1Mul.ARM64.Standard (EntryMemory EntryCode SamePublic inputPoint scalarValue
  outerStack entryOutput stepsBound functional_trace_ethlib generic_path)

structure ScalarInvocation (base : Word) (s : State) : Prop where
  pc : s.pc = scalarBase base
  loaded : (wrapperImageAt base (.scalar .wrapper)).CodeLoaded s.mem
  live : s.status = .Running
  aligned : s.spAligned = true
  memory : EntryMemory (scalarBase base) s
  code : EntryCode (scalarBase base) s
  valid : BlsG1Neg.Valid (readPoint s.mem (s.readReg64 .x0))
  curve : onCurve (inputPoint s)
  scalar : scalarValue s = blsX

structure ScalarResult (entry out : State) : Prop where
  returnFacts : BlsG1Double.ARM64.ReturnFacts entry out
  status : out.readReg64 .x0 = 0
  represent : G1.projectiveEq (decode (readPoint out.mem (entry.readReg64 .x2)))
    (G1.mulNat (inputPoint entry) blsX) = true
  valid : BlsG1Neg.Valid (readPoint out.mem (entry.readReg64 .x2))
  curve : onCurve (decode (readPoint out.mem (entry.readReg64 .x2)))
  frame : ∀ p, ¬ (outerStack entry).Contains p → ¬ (entryOutput entry).Contains p →
    out.mem.cells p = entry.mem.cells p

private theorem scalar_result {base : Word} {entry out : State}
    (call : ScalarInvocation base entry)
    (result : pointValue out.mem (entry.readReg64 .x2) =
      coordinates (BlsG1Mul.reference (scalarValue entry) (inputPoint entry)))
    (projective : G1.projectiveEq (decode (readPoint out.mem (entry.readReg64 .x2)))
      (G1.mulNat (inputPoint entry) (scalarValue entry)) = true)
    (returns : BlsG1Double.ARM64.ReturnFacts entry out) (status : out.readReg64 .x0 = 0)
    (frame : ∀ p, ¬ (outerStack entry).Contains p → ¬ (entryOutput entry).Contains p →
      out.mem.cells p = entry.mem.cells p) :
    ScalarResult entry out := by
  obtain ⟨canonical, decoded⟩ := BlsG1Mul.decoded_point result
  refine ⟨returns, status, ?_, canonical, ?_, frame⟩
  · simpa only [call.scalar] using projective
  · rw [decoded]
    exact BlsG1Mul.reference_on_curve _ _ call.curve

/-- Execute the actual rebased scalar child twice from equal public call shapes. -/
theorem scalar_pair {base : Word} {s t : State}
    (a : ScalarInvocation base s) (b : ScalarInvocation base t) (same : SamePublic s t) :
    ∃ outS outT events, events.length = stepsBound ∧
      LinkedExecution (wrapperImageAt base) s events outS ∧
      LinkedExecution (wrapperImageAt base) t events outT ∧
      ScalarResult s outS ∧ ScalarResult t outT := by
  obtain ⟨outS, outT, events, pathS, pathT, count, valS, valT, projS, projT, retS, retT,
    statusS, statusT, frameS, frameT⟩ :=
    functional_trace_ethlib same a.pc b.pc a.loaded b.loaded a.live b.live a.aligned b.aligned
      a.memory b.memory a.code b.code a.valid b.valid a.curve b.curve
  exact ⟨outS, outT, events, count, embed_scalar (generic_path pathS),
    embed_scalar (generic_path pathT), scalar_result a valS projS retS statusS frameS,
    scalar_result b valT projT retT statusT frameT⟩

end Crypto.BlsG1InSubgroup.ARM64
