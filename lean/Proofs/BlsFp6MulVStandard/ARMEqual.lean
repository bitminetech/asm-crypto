import Proofs.BlsFp6MulVStandard.ARMAmbient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp6MulVStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

structure VerifiedRun {base : Word} (c : Call base) (env : c.Environment) (fpcr : BitVec 32)
    (serial scheduled : State) (obs : List InstructionObservation) : Prop where
  instructionCount : obs.length = 158
  serialPath : LinkedExecution (family c.cpu.pc) c.cpu obs serial
  scheduledPath : LinkedSchedule (family c.cpu.pc) env 0 c.cpu obs scheduled
  fpcrPath : FramedSchedule c.cpu.pc env framedStep (framedAmbient env) 0
    ⟨c.cpu, fpcr⟩ obs ⟨scheduled, fpcr⟩
  output : Result c scheduled
  serialFrame : ∀ p, ¬ (scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p
  scheduledFrame : ∀ p, (scope c.cpu).protected p → ¬ (scope c.cpu).exclusive p →
    scheduled.mem.cells p = c.cpu.mem.cells p
  accesses : ∀ e ∈ obs, CallAccess (scope c.cpu) (observedAccessEvent e)

theorem paired_equal {base : Word} (a b : Call base) (ea : a.Environment) (eb : b.Environment)
    (fpcrA fpcrB : BitVec 32) (same : SamePublic a.cpu b.cpu) :
    ∃ sa sb ta tb obs,
      VerifiedRun a ea fpcrA sa ta obs ∧ VerifiedRun b eb fpcrB sb tb obs := by
  obtain ⟨ha, la, ca, ra, sa, ta, actualA, scheduleA, resultA, frameA, heldA, accessA⟩ := ambient_result a ea
  obtain ⟨hb, lb, cb, rb, sb, tb, actualB, scheduleB, resultB, frameB, heldB, accessB⟩ := ambient_result b eb
  have equal := paired_calls a b same ra rb
  have verifiedA : VerifiedRun a ea fpcrA sa ta (traceFor a.CallState ha la ca) :=
    ⟨trace_cost ra, actualA, scheduleA, scheduledFPCR scheduleA _, resultA, frameA, heldA, accessA⟩
  have verifiedB : VerifiedRun b eb fpcrB sb tb (traceFor b.CallState hb lb cb) :=
    ⟨trace_cost rb, actualB, scheduleB, scheduledFPCR scheduleB _, resultB, frameB, heldB, accessB⟩
  exact ⟨sa, sb, ta, tb, _, verifiedA, equal.symm ▸ verifiedB⟩

def Executed {base : Word} (c : Call base) (env : c.Environment)
    (events : List InstructionObservation) (out : State) : Prop :=
  LinkedSchedule (family c.cpu.pc) env 0 c.cpu events out ∧
  (∀ fpcr, FramedSchedule c.cpu.pc env framedStep (framedAmbient env) 0
    ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
  ∃ serial, LinkedExecution (family c.cpu.pc) c.cpu events serial ∧
    (∀ p, ¬ (scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
    (∀ p, (scope c.cpu).protected p → ¬ (scope c.cpu).exclusive p →
      out.mem.cells p = c.cpu.mem.cells p)

def VerifiedRun.executed {base : Word} {c : Call base} {env : c.Environment} {fpcr serial out events}
    (r : VerifiedRun c env fpcr serial out events) : Executed c env events out :=
  ⟨r.scheduledPath, scheduledFPCR r.scheduledPath, serial, r.serialPath, r.serialFrame, r.scheduledFrame⟩

def specification : Crypto.HMACSHA256.BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope c := scope c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := Result
  stepBound := fun _ => 158
  scheduled := Executed
  costed := fun c env profile events out cost => Executed c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp6_mul_v

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_, _, _, route, _, _, serial, out, result, frame, held, access⟩ := ambient_result c env
    have execution : Executed c env _ _ := ⟨out, scheduledFPCR out, _, serial, frame, held⟩
    exact ⟨_, _, execution, Nat.le_of_eq (trace_cost route), result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b ea eb same profile
    obtain ⟨_, _, _, _, events, ra, rb⟩ := paired_equal a b ea eb 0 0 same
    exact ⟨_, _, events, _, ⟨ra.executed, rfl⟩, ⟨rb.executed, rfl⟩⟩

end bls_fp6_mul_v

#print axioms bls_fp6_mul_v.equal

end Crypto.BlsFp6MulVStandard.ARM64
