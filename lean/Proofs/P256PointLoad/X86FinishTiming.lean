import Proofs.P256PointLoad.X86ReturnResult
import Proofs.P256PointLoad.X86PrefixTiming

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

private theorem compared_then_branch (s : Cpu) :
    execute (compareOutput ++ [compareResult]) s = step compareResult (execute compareOutput s) := by
  rw [Crypto.Poly1305.X86_64.execute_append]
  rfl

private theorem success_observations (s : Cpu) : Crypto.Poly1305.X86_64.dataEvents [successStatus] s = some [] := rfl

private theorem success_path_ready (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 7#64) = true) (accepted : s.flags.zf = true) :
    (step compareResult s).rip = s.rip + 2#64 ∧
      (execute [successStatus] (step compareResult s)).ms = none := by
  have branch := scanned_branch s live target
  refine ⟨?_, ?_⟩
  · rw [branch, if_pos accepted]
    rfl
  · have done := (outcome_effect s live target).running
    change (if s.flags.zf then step successStatus (step compareResult s) else step compareResult s).ms = none at done
    rw [if_pos accepted] at done
    exact done

attribute [local irreducible] compareOutput selectOutcome execute step parentTrace

theorem finish_public {s t : Cpu} (same : PublicAddresses s t) (liveA : s.ms = none) (liveB : t.ms = none)
    (canonicalA : canonical ((execute compareOutput s).rip + 7#64) = true)
    (canonicalB : canonical ((execute compareOutput t).rip + 7#64) = true)
    (decision : (execute compareOutput s).flags.zf = true ↔ (execute compareOutput t).flags.zf = true) :
    finishTrace s = finishTrace t := by
  let scanned := execute compareOutput s
  let other := execute compareOutput t
  have scanA := scan_effect s liveA
  have scanB := scan_effect t liveB
  have branchA := scanned_branch scanned scanA.running canonicalA
  have branchB := scanned_branch other scanB.running canonicalB
  have liveAfterA : (execute (compareOutput ++ [compareResult]) s).ms = none := by
    rw [compared_then_branch, branchA]
    exact scanA.running
  have liveAfterB : (execute (compareOutput ++ [compareResult]) t).ms = none := by
    rw [compared_then_branch, branchB]
    exact scanB.running
  have data := parent_public scan_checked same.pc liveAfterA liveAfterB
    (by rw [finish_observations s liveA, finish_observations t liveB, same.stack])
  unfold finishTrace
  rw [data]
  by_cases accepted : (execute compareOutput s).flags.zf = true
  · have otherAccepted : (execute compareOutput t).flags.zf = true := decision.mp accepted
    simp only [if_pos accepted, if_pos otherAccepted]
    apply congrArg (fun trace => parentTrace (compareOutput ++ [compareResult]) t ++ trace)
    have readyA := success_path_ready scanned scanA.running canonicalA (show scanned.flags.zf = true from accepted)
    have readyB := success_path_ready other scanB.running canonicalB (show other.flags.zf = true from otherAccepted)
    have scanPC : scanned.rip = other.rip := by
      rw [show scanned.rip = _ from scanA.pc, show other.rip = _ from scanB.pc, same.pc]
    have pos := readyA.1.trans ((congrArg (fun pc => pc + 2#64) scanPC).trans readyB.1.symm)
    exact parent_public success_checked pos readyA.2 readyB.2
      ((success_observations (step compareResult scanned)).trans (success_observations (step compareResult other)).symm)
  · have otherRejected : (execute compareOutput t).flags.zf ≠ true := fun h => accepted (decision.mpr h)
    simp only [if_neg accepted, if_neg otherRejected]

theorem return_public {base : Val} {a b : Invocation base} {s t : Cpu} {x y : Nat}
    (same : SamePublic a b) (left : Engine a s) (right : Engine b t)
    (pcA : s.rip = base + 434#64) (pcB : t.rip = base + 434#64)
    (leftValues : (workAt a.cpu).Computed (byteView s.mem) x y)
    (rightValues : (workAt b.cpu).Computed (byteView t.mem) x y)
    (liveA : (execute leave (selectOutcome (execute compareOutput s))).ms = none)
    (liveB : (execute leave (selectOutcome (execute compareOutput t))).ms = none) :
    finishTrace s ++ leaveTrace (selectOutcome (execute compareOutput s)) =
      finishTrace t ++ leaveTrace (selectOutcome (execute compareOutput t)) := by
  let scannedA := execute compareOutput s
  let scannedB := execute compareOutput t
  let nextA := selectOutcome scannedA
  let nextB := selectOutcome scannedB
  have scanA := scan_effect s left.running
  have scanB := scan_effect t right.running
  have tailTarget : canonical (base + 494#64) = true := ((a.executable .parent).code 494 (by decide +kernel)).1
  have targetA : canonical (scannedA.rip + 7#64) = true := by
    rw [show scannedA.rip = _ from scanA.pc, pcA]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tailTarget
  have targetB : canonical (scannedB.rip + 7#64) = true := by
    rw [show scannedB.rip = _ from scanB.pc, pcB]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using tailTarget
  have start := same.addresses left right (pcA.trans pcB.symm)
  have compare := finish_public start left.running right.running targetA targetB
    ((curve_test left leftValues).trans (curve_test right rightValues).symm)
  have endA := outcome_effect scannedA scanA.running targetA
  have endB := outcome_effect scannedB scanB.running targetB
  have regs (r : GPR) (keep : r = .rbp ∨ r = .rbx ∨ r = .r15)
      (matchInput : s.regs.get r = t.regs.get r) : nextA.regs.get r = nextB.regs.get r := by
    rw [show nextA.regs.get r = _ from outcome_keeps scannedA scanA.running targetA r keep,
      show nextB.regs.get r = _ from outcome_keeps scannedB scanB.running targetB r keep,
      scan_keeps s left.running r keep, scan_keeps t right.running r keep, matchInput]
  have after : PublicAddresses nextA nextB := by
    refine ⟨?_, ?_, regs .rbp (.inl rfl) start.input, regs .rbx (.inr (.inl rfl)) start.output,
      regs .r15 (.inr (.inr rfl)) start.constants⟩
    · rw [show nextA.rip = _ from endA.pc, show nextB.rip = _ from endB.pc,
        show scannedA.rip = _ from scanA.pc, show scannedB.rip = _ from scanB.pc, start.pc]
    · rw [show nextA.regs.get .rsp = _ from endA.stack, show nextB.regs.get .rsp = _ from endB.stack,
        show scannedA.regs.get .rsp = _ from scanA.stack, show scannedB.regs.get .rsp = _ from scanB.stack, start.stack]
  exact congrArg₂ List.append compare (leave_public after endA.running endB.running liveA liveB)

theorem finish_trace_bound (s : Cpu) :
    (finishTrace s ++ leaveTrace (selectOutcome (execute compareOutput s))).length ≤ 40 := by
  by_cases accepted : (execute compareOutput s).flags.zf = true
  · simp only [finishTrace, if_pos accepted, leaveTrace, List.length_append, parent_trace_length]
    decide +kernel
  · simp only [finishTrace, if_neg accepted, leaveTrace, List.length_append, List.length_nil, parent_trace_length]
    decide +kernel

end Crypto.P256.PointLoad.X86_64
