import Proofs.BlsFp6MulVStandard.ARMAmbient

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

#print axioms paired_equal

end Crypto.BlsFp6MulVStandard.ARM64
