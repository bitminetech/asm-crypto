import Proofs.KzgDomain.ARMCorrectness
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.Domain.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation observedAccessEvent)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Word) where
  cpu : State
  ready : Invocation base cpu

structure PublicCall {base : Word} (a b : Call base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  destination : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

abbrev Environment {base : Word} (c : Call base) := BorrowEnvironment (scope base c.cpu) (fun _ => True)

def stepBound : Nat :=
  10 + Crypto.Kzg.RootsOfUnity.ARM64.stepBound 4096 + 4 + Crypto.KzgBitReversal.ARM64.stepBound 12 32 + 7

/-- Both calls execute at their verified linked targets in one physical schedule.
The reversal uses its checked native semantics with the same environment at the accumulated tick. -/
inductive Scheduled {base : Word} (call : Call base) (env : Environment call) : List InstructionObservation → State → Prop where
  | phases {initial roots prepare reverse finish : List InstructionObservation} {rootEntry middle revEntry reversed out : State}
      (first : FirstCall call.ready env initial roots rootEntry middle)
      (second : SecondCall call.ready first.before_reversal env (initial ++ roots).length prepare reverse revEntry reversed)
      (last : FinishRun base call.cpu reversed env (((initial ++ roots) ++ prepare) ++ reverse).length finish out) :
      Scheduled call env ((((initial ++ roots) ++ prepare) ++ reverse) ++ finish) out

theorem Invocation.executable {base : Word} (call : Call base) (env : Environment call) :
    ∃ trace out, Scheduled call env trace out := by
  obtain ⟨_, _, _, _, first⟩ := call.ready.first_call env
  obtain ⟨_, _, _, _, second⟩ := first.second_call
  obtain ⟨out, _, final⟩ := run_finish first second
  exact ⟨_, out, .phases first second final⟩

theorem Scheduled.safe {base : Word} {c : Call base} {env : Environment c}
    {trace : List InstructionObservation} {out : State} (run : Scheduled c env trace out) :
    trace.length ≤ stepBound ∧ Result base c.cpu out ∧
      ∀ e ∈ trace, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  cases run with
  | phases first second last =>
    refine ⟨?_, completed_value first second last, ?_⟩
    · simp only [stepBound, List.length_append, first.firstSteps, second.wrapperSteps, last.steps]
      have := first.rootSteps
      have := second.reverseSteps
      omega
    · intro e member
      simp only [List.mem_append] at member
      rcases member with (((entry | root) | prepare) | reverse) | finish
      · exact first.granted e entry
      · exact widen_access c.ready.roots_share c.ready.roots_use (first.root.accesses e root)
      · exact second.wrapperAccess e prepare
      · exact widen_access (reversal_share c.ready first.before_reversal) (reversal_use c.ready first.before_reversal)
          (second.reverseAccess e reverse)
      · exact last.access e finish

theorem Scheduled.public_trace {base : Word} {a b : Call base}
    {envA : Environment a} {envB : Environment b} {traceA traceB : List InstructionObservation} {outA outB : State}
    (shared : PublicCall a b) (left : Scheduled a envA traceA outA) (right : Scheduled b envB traceB outB) :
    traceA = traceB := by
  cases left with
  | phases firstA secondA lastA =>
    cases right with
    | phases firstB secondB lastB =>
      rw [firstA.firstTrace, firstB.firstTrace, secondA.wrapperTrace, secondB.wrapperTrace,
        secondA.reverseTrace, secondB.reverseTrace, lastA.trace, lastB.trace,
        firstA.before_reversal.stack, firstB.before_reversal.stack,
        paired_roots_trace firstA.root firstB.root shared.stack shared.destination]
      simp only [localStack, shared.stack, shared.destination, shared.link]

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Scheduled c env trace out
  costed := fun {_} c env profile trace out cost => Scheduled c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_domain

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace, out, ran⟩ := Invocation.executable call env
    obtain ⟨bound, value, safe⟩ := ran.safe
    exact ⟨out, trace, ran, bound, value, fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ safe item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨traceA, outA, left⟩ := Invocation.executable a envA
    obtain ⟨traceB, outB, right⟩ := Invocation.executable b envB
    have same := Scheduled.public_trace shared left right
    rw [← same] at right
    exact ⟨outA, outB, traceA, (traceA.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

#print axioms equal

end kzg_domain
end Crypto.Kzg.Domain.ARM64
