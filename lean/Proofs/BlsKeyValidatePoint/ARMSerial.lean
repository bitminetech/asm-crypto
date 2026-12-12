import Proofs.BlsKeyValidatePoint.ARMSubgroupResources
import Proofs.BlsKeyValidatePoint.ARMPlatform

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes pairedBound)
open Crypto.BlsG1InSubgroup.ARM64 (reboundCount)
open Crypto.HMACSHA256.ARM64 (savedRegister)

structure SerialResources (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  code : (imageAt base .wrapper).CodeLoaded s.mem
  parser : ParserResources base s
  subgroup : SubgroupStatic base s
  outputValid : (outputPoint s).Valid
  outputApart : (outputPoint s).Disjoint (stack s)
  outputWrite : ∀ p, (outputPoint s).Contains p → s.mem.canWrite p 1 = true

structure SamePublic (s t : State) : Prop where
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr
  bytes : inputBytes s = inputBytes t

structure SerialResult (s t : State) : Prop where
  status : t.readReg64 .x0 = BlsKeyValidatePoint.status (inputBytes s)
  output : ∀ p, BlsKeyValidatePoint.reference (inputBytes s) = some p →
    BlsG1Double.readPoint t.mem (outputPoint s).base = p
  frame : ∀ p, ¬ (stack s).Contains p →
    (BlsKeyValidatePoint.reference (inputBytes s) = none ∨ ¬ (outputPoint s).Contains p) →
    t.mem.cells p = s.mem.cells p
  pc : t.pc = s.readReg64 .lr
  stackRestored : t.sp = s.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def instructionBound : Nat := pairedBound + reboundCount + 60

private theorem rejected_result {s t : State} (r : Rejected s t)
    (rejected : BlsKeyValidatePoint.reference (inputBytes s) = none) : SerialResult s t := by
  refine ⟨?_, ?_, (fun p away _ => r.frame p away), r.returned, r.stack, r.live, r.saved⟩
  · simpa [BlsKeyValidatePoint.status, rejected] using r.status
  · intro p found
    rw [rejected] at found
    contradiction

private theorem parser_invalid {bytes : BlsFpNeg.FieldElement}
    (bad : BlsG1Uncompress.reference bytes = none) : BlsKeyValidatePoint.reference bytes = none := by
  rw [reference_compose, bad]
  rfl

private theorem infinity_invalid {bytes : BlsFpNeg.FieldElement} {p : BlsG1Neg.Point}
    (parsed : BlsG1Uncompress.reference bytes = some p) (infinity : finite p = false) :
    BlsKeyValidatePoint.reference bytes = none := by
  rw [reference_compose, parsed, Option.filter_some, infinity]
  rfl

private theorem as_launched {base : Address} {s u : State} {events point}
    (entry : PhysicalSubgroupEntry base s u events point) :
    SubgroupLaunched base s u (subgroupPrefix base s events) :=
  ⟨entry.path, entry.position, entry.argument, entry.result, entry.output, entry.link, entry.frame, entry.saved⟩

private theorem subgroup_serial_result {base : Address} {s u after t : State} {events p}
    (res : SerialResources base s)
    (accepted : BlsG1Uncompress.reference (inputBytes s) = some p) (nonzero : finite p = true)
    (entry : PhysicalSubgroupEntry base s u events p) (same : SubgroupFinished u after)
    (unchanged : ∀ p, ¬ (stack s).Contains p → after.mem.cells p = s.mem.cells p)
    (result : DecodeReturn s after t (BlsG1InSubgroup.reference (BlsG1Double.readPoint u.mem (u.readReg64 .x0)))) :
    SerialResult s t := by
  rw [entry.point] at result
  have reference : BlsKeyValidatePoint.reference (inputBytes s) =
      if BlsG1InSubgroup.reference p then some p else none := by
    rw [reference_compose, accepted, Option.filter_some, nonzero]
    rfl
  refine ⟨?_, ?_, ?_, result.pc, result.stack, result.live, result.saved⟩
  · rw [result.value, BlsKeyValidatePoint.status, reference]
    cases BlsG1InSubgroup.reference p <;> rfl
  · intro point found
    cases member : BlsG1InSubgroup.reference p
    · rw [reference, member] at found
      contradiction
    · rw [reference, member] at found
      cases found
      exact (result.point member).trans
        ((subgroup_keeps_point (as_launched entry) same (stack_valid res.parser.stackAvailable)).trans entry.point)
  · intro loc away frame
    apply (result.outside loc ?_).trans (unchanged loc away)
    rcases frame with rejected | disjoint
    · left
      cases member : BlsG1InSubgroup.reference p
      · rfl
      · rw [reference, member] at rejected
        contradiction
    · exact Or.inr disjoint

theorem paired_serial {base : Address} {s t : State}
    (a : SerialResources base s) (b : SerialResources base t) (same : SamePublic s t) :
    ∃ u v events, LinkedExecution (imageAt base) s events u ∧
      LinkedExecution (imageAt base) t events v ∧ events.length ≤ instructionBound ∧
      SerialResult s u ∧ SerialResult t v := by
  cases parsed : BlsG1Uncompress.reference (inputBytes s) with
  | none =>
    obtain ⟨u, v, events, left, right, bound, resultA, resultB⟩ :=
      paired_parser_reject a.parser b.parser a.pc b.pc a.live b.live a.code b.code
        same.stack same.input same.link same.bytes parsed
    exact ⟨u, v, events, left, right, by unfold instructionBound; omega,
      rejected_result resultA (parser_invalid parsed), rejected_result resultB (parser_invalid (same.bytes ▸ parsed))⟩
  | some p =>
    have parsedB : BlsG1Uncompress.reference (inputBytes t) = some p := same.bytes ▸ parsed
    obtain ⟨_, beganA⟩ := launch_parser a.parser a.pc a.live a.code
    obtain ⟨_, beganB⟩ := launch_parser b.parser b.pc b.live b.code
    obtain ⟨_, _, parserEvents, parserCost, parserA, parserB, parsedA, parsedResultB⟩ :=
      paired_parser beganA beganB same.stack same.input same.bytes
    cases nonzero : finite p with
    | false =>
      obtain ⟨closeA, gateA⟩ := check_point a.parser a.code beganA parserA parsedA parsed
      obtain ⟨closeB, gateB⟩ := check_point b.parser b.code beganB parserB parsedResultB parsedB
      rw [nonzero] at gateA gateB
      obtain ⟨u, runA, rejectedA⟩ := finish_rejected a.parser a.code beganA parsedA gateA.path gateA.pc
        gateA.stack gateA.memory gateA.live
      obtain ⟨v, runB, rejectedB⟩ := finish_rejected b.parser b.code beganB parsedResultB gateB.path gateB.pc
        gateB.stack gateB.memory gateB.live
      have traceEq :
          checkedPointPrefix base s parserEvents false ++ returnEvents (base + 240#64) (s.sp - 256#64) (s.readReg64 .lr) =
          checkedPointPrefix base t parserEvents false ++ returnEvents (base + 240#64) (t.sp - 256#64) (t.readReg64 .lr) := by
        rw [show checkedPointPrefix base s parserEvents false = checkedPointPrefix base t parserEvents false by
          simp only [checkedPointPrefix, same.stack], same.stack, same.link]
      refine ⟨u, v, _, runA, traceEq.symm ▸ runB, ?_,
        rejected_result rejectedA (infinity_invalid parsed nonzero),
        rejected_result rejectedB (infinity_invalid parsedB nonzero)⟩
      have epilogue : (returnEvents (base + 240#64) (s.sp - 256#64) (s.readReg64 .lr)).length = 9 := rfl
      have entry : (parserPrefix base s.sp).length = 12 := rfl
      simp only [checkedPointPrefix, List.length_append, List.length_cons, List.length_nil,
        entry, epilogue, finiteTrace_length, instructionBound]
      omega
    | true =>
        obtain ⟨enteredA, openA⟩ := enter_subgroup a.parser a.code beganA parserA parsedA parsed nonzero
        obtain ⟨enteredB, openB⟩ := enter_subgroup b.parser b.code beganB parserB parsedResultB parsedB nonzero
        have subgroupSame : BlsG1InSubgroup.ARM64.SamePublic enteredA enteredB := by
          have sp : enteredA.sp = enteredB.sp := by rw [openA.position, openB.position, same.stack]
          exact ⟨sp, openA.argument.trans (sp.trans openB.argument.symm),
            openA.result.trans ((congrArg (· + 144#64) sp).trans openB.result.symm),
            openA.link.trans openB.link.symm⟩
        obtain ⟨afterA, afterB, subgroupEvents, subgroupCost, subgroupA, subgroupB, groupedA, groupedB⟩ :=
          paired_subgroup_full (subgroup_admission a.parser a.subgroup openA parsed)
            (subgroup_admission b.parser b.subgroup openB parsedB) subgroupSame
        obtain ⟨resA, noWriteA⟩ := subgroup_after (as_launched openA) subgroupA groupedA a.parser a.outputValid a.outputApart a.outputWrite
        obtain ⟨resB, noWriteB⟩ := subgroup_after (as_launched openB) subgroupB groupedB b.parser b.outputValid b.outputApart b.outputWrite
        have combinedA := openA.path.append subgroupA
        have combinedB := openB.path.append subgroupB
        obtain ⟨u, tailA, tailCost, resultA⟩ := finish_subgroup resA (groupedA.returned.trans openA.link)
          groupedA.live (combinedA.keeps_code a.code)
        obtain ⟨v, tailB, _, resultB⟩ := finish_subgroup resB (groupedB.returned.trans openB.link)
          groupedB.live (combinedB.keeps_code b.code)
        have firstSame : subgroupPrefix base s parserEvents = subgroupPrefix base t parserEvents := by
          simp only [subgroupPrefix, checkedPointPrefix, same.stack]
        have lastSame : subgroupFinishTrace base afterA (outputPoint s).base (s.readReg64 .lr)
              (BlsG1InSubgroup.reference (BlsG1Double.readPoint enteredA.mem (enteredA.readReg64 .x0))) =
            subgroupFinishTrace base afterB (outputPoint t).base (t.readReg64 .lr)
              (BlsG1InSubgroup.reference (BlsG1Double.readPoint enteredB.mem (enteredB.readReg64 .x0))) := by
          simp only [subgroupFinishTrace, groupedA.stack, groupedB.stack, subgroupSame.stack,
            outputPoint, same.output, same.link, openA.point, openB.point]
        refine ⟨u, v, _, combinedA.append tailA, ?_, ?_,
          subgroup_serial_result a parsed nonzero openA groupedA noWriteA resultA,
          subgroup_serial_result b parsedB nonzero openB groupedB noWriteB resultB⟩
        · rw [firstSame, lastSame]
          exact combinedB.append tailB
        · simp only [List.length_append, subgroup_prefix_count, subgroupCost, instructionBound]
          omega

#print axioms paired_serial

end Crypto.BlsKeyValidatePoint.ARM64
