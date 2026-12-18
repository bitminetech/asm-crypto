import Proofs.BlsG2Decode.ARMSubgroupJoin
import Proofs.BlsG2Decode.ARMEnterSubgroup

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (inputBytes pairedBound)
open Crypto.BlsG2InSubgroup.ARM64 (stepsBound)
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
  status : t.readReg64 .x0 = BlsG2Decode.status (inputBytes s)
  output : ∀ p, BlsG2Decode.reference (inputBytes s) = some p →
    BlsG2Double.readPoint t.mem (outputPoint s).base = p
  frame : ∀ p, ¬ (stack s).Contains p →
    (BlsG2Decode.reference (inputBytes s) = none ∨ ¬ (outputPoint s).Contains p) →
    t.mem.cells p = s.mem.cells p
  pc : t.pc = s.readReg64 .lr
  stackRestored : t.sp = s.sp
  live : t.status = .Running
  platform : BlsG2MulNegX.ARM64.Platform s t
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def instructionBound : Nat := pairedBound + stepsBound + 65

private theorem rejected_result {s t : State} (r : Rejected s t)
    (invalid : BlsG2Uncompress.reference (inputBytes s) = none) : SerialResult s t := by
  have rejected : BlsG2Decode.reference (inputBytes s) = none := by
    rw [native_reference, invalid]
    rfl
  refine ⟨?_, ?_, (fun p away _ => r.frame p away), r.returned, r.stack, r.live, r.platform, r.saved⟩
  · simpa [BlsG2Decode.status, rejected] using r.status
  · intro p found
    rw [rejected] at found
    contradiction

private theorem as_launched {base : Address} {s u : State} {events point}
    (entry : PhysicalSubgroupEntry base s u events point) :
    SubgroupLaunched base s u (subgroupPrefix base s events) :=
  ⟨entry.path, entry.position, entry.argument, entry.result, entry.output, entry.link, entry.frame, entry.saved⟩

private theorem subgroup_serial_result {base : Address} {s u after t : State} {events p}
    (res : SerialResources base s)
    (accepted : BlsG2Uncompress.reference (inputBytes s) = some p)
    (entry : PhysicalSubgroupEntry base s u events p) (same : SubgroupFinished u after)
    (unchanged : ∀ p, ¬ (stack s).Contains p → after.mem.cells p = s.mem.cells p)
    (result : DecodeReturn s after t (BlsG2InSubgroup.test (BlsG2Double.decode (BlsG2Double.readPoint u.mem (u.readReg64 .x0))))) :
    SerialResult s t := by
  rw [entry.point] at result
  have reference : BlsG2Decode.reference (inputBytes s) =
      if BlsG2InSubgroup.test (BlsG2Double.decode p) then some p else none := by
    rw [native_reference, accepted, Option.filter_some]
  refine ⟨?_, ?_, ?_, result.pc, result.stack, result.live,
    entry.platform.trans (same.platform.trans result.platform), result.saved⟩
  · rw [result.value, BlsG2Decode.status, reference]
    cases BlsG2InSubgroup.test (BlsG2Double.decode p) <;> rfl
  · intro point found
    cases member : BlsG2InSubgroup.test (BlsG2Double.decode p)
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
      cases member : BlsG2InSubgroup.test (BlsG2Double.decode p)
      · rfl
      · rw [reference, member] at rejected
        contradiction
    · exact Or.inr disjoint

theorem paired_serial {base : Address} {s t : State}
    (a : SerialResources base s) (b : SerialResources base t) (same : SamePublic s t) :
    ∃ u v events, LinkedExecution (imageAt base) s events u ∧
      LinkedExecution (imageAt base) t events v ∧ events.length ≤ instructionBound ∧
      SerialResult s u ∧ SerialResult t v := by
  cases parsed : BlsG2Uncompress.reference (inputBytes s) with
  | none =>
    obtain ⟨u, v, events, left, right, bound, resultA, resultB⟩ :=
      paired_parser_reject a.parser b.parser a.pc b.pc a.live b.live a.code b.code
        same.stack same.input same.link same.bytes parsed
    exact ⟨u, v, events, left, right, by unfold instructionBound; omega,
      rejected_result resultA parsed, rejected_result resultB (same.bytes ▸ parsed)⟩
  | some p =>
    have parsedB : BlsG2Uncompress.reference (inputBytes t) = some p := same.bytes ▸ parsed
    have beganA := parser_admitted a.parser a.pc a.live a.code
    have beganB := parser_admitted b.parser b.pc b.live b.code
    obtain ⟨_, _, parserEvents, parserCost, parserA, parserB, parsedA, parsedResultB⟩ :=
      paired_parser (entryA := parserEntry a.parser a.pc a.live a.code)
        (entryB := parserEntry b.parser b.pc b.live b.code) beganA beganB same.stack same.input same.bytes
    obtain ⟨enteredA, openA⟩ := enter_subgroup a.parser a.code beganA parserA parsedA parsed
    obtain ⟨enteredB, openB⟩ := enter_subgroup b.parser b.code beganB parserB parsedResultB parsedB
    have subgroupSame : BlsG2InSubgroup.ARM64.Same enteredA enteredB := by
      have sp : enteredA.sp = enteredB.sp := by rw [openA.position, openB.position, same.stack]
      exact ⟨sp, openA.argument.trans (sp.trans openB.argument.symm),
        openA.result.trans ((congrArg (· + 288#64) sp).trans openB.result.symm),
        openA.link.trans openB.link.symm⟩
    obtain ⟨afterA, afterB, subgroupEvents, subgroupCost, subgroupA, subgroupB, groupedA, groupedB⟩ :=
      paired_subgroup_full (admit_subgroup (openA.atPredicate parsed) a.subgroup a.parser.stackAvailable a.parser.alignedStack
        a.parser.stackRead a.parser.stackWrite)
        (admit_subgroup (openB.atPredicate parsedB) b.subgroup b.parser.stackAvailable b.parser.alignedStack
        b.parser.stackRead b.parser.stackWrite) subgroupSame
    obtain ⟨resA, noWriteA⟩ := subgroup_after (as_launched openA) subgroupA groupedA a.parser a.outputValid a.outputApart a.outputWrite
    obtain ⟨resB, noWriteB⟩ := subgroup_after (as_launched openB) subgroupB groupedB b.parser b.outputValid b.outputApart b.outputWrite
    have combinedA := openA.path.append subgroupA
    have combinedB := openB.path.append subgroupB
    obtain ⟨u, tailA, tailCost, resultA⟩ := finish_subgroup resA (groupedA.returned.trans openA.link)
      groupedA.live (combinedA.keeps_code a.code)
    obtain ⟨v, tailB, _, resultB⟩ := finish_subgroup resB (groupedB.returned.trans openB.link)
      groupedB.live (combinedB.keeps_code b.code)
    have firstSame : subgroupPrefix base s parserEvents = subgroupPrefix base t parserEvents := by
      simp only [subgroupPrefix, same.stack]
    have lastSame : subgroupFinishTrace base afterA (outputPoint s).base (s.readReg64 .lr)
          (BlsG2InSubgroup.test (BlsG2Double.decode (BlsG2Double.readPoint enteredA.mem (enteredA.readReg64 .x0)))) =
        subgroupFinishTrace base afterB (outputPoint t).base (t.readReg64 .lr)
          (BlsG2InSubgroup.test (BlsG2Double.decode (BlsG2Double.readPoint enteredB.mem (enteredB.readReg64 .x0)))) := by
      have sameSp : afterA.sp = afterB.sp :=
        groupedA.stack.trans (subgroupSame.stack.trans groupedB.stack.symm)
      simp only [subgroupFinishTrace, sameSp,
        outputPoint, same.output, same.link, openA.point, openB.point]
    refine ⟨u, v, _, combinedA.append tailA, ?_, ?_,
      subgroup_serial_result a parsed openA groupedA noWriteA resultA,
      subgroup_serial_result b parsedB openB groupedB noWriteB resultB⟩
    · rw [firstSame, lastSame]
      exact combinedB.append tailB
    · simp only [List.length_append, subgroup_prefix_count, instructionBound]
      omega

#print axioms paired_serial

end Crypto.BlsG2Decode.ARM64
