import Proofs.BlsSimpleSwu.ARMEqual
import Models.ARM64CallFrame

namespace Crypto.BlsSimpleSwu.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule Operation)
open Crypto.ARM64.CallFrame (State)
open Crypto.ChaCha20.ARM64 (execute)

def HardwareFPCRFrames (step : Arm64.Instr → State → State → Prop) : Prop :=
  ∀ op before after, Operation op → step op before after → after.fpcr = before.fpcr

def modelStep (i : Arm64.Instr) (before after : State) : Prop :=
  after = ⟨execute i before.cpu, before.fpcr⟩

def modelEnvironment {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : State) : State :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

inductive FramedSchedule (image : Image → Arm64.Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (step : Arm64.Instr → State → State → Prop)
    (advance : Nat → State → State) :
    Nat → State → List InstructionObservation → State → Prop where
  | nil tick s : FramedSchedule image env step advance tick s [] s
  | cons {tick before after out op routine tail}
      (allowed : Operation op)
      (ambient : (advance tick before).cpu = env.advance tick before.cpu)
      (live : (advance tick before).cpu.status = .Running)
      (site : (image routine).fetch (advance tick before).cpu.pc = some op)
      (fetch : (image routine).fetchMem (advance tick before).cpu.mem (advance tick before).cpu.pc = some op)
      (actual : step op (advance tick before) after)
      (model : after.cpu = execute op (advance tick before).cpu)
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (advance tick before).cpu))
        (env.event tick before.cpu))
      (rest : FramedSchedule image env step advance (tick + 1) after tail out) :
      FramedSchedule image env step advance tick before
        (instructionObservation op (advance tick before).cpu :: tail) out

theorem FramedSchedule.preservesFPCR {image scope env step advance tick before events out}
    (frames : HardwareFPCRFrames step)
    (environmentFrames : ∀ tick before, (advance tick before).fpcr = before.fpcr)
    (run : @FramedSchedule image scope env step advance tick before events out) :
    out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | cons allowed _ _ _ _ actual _ _ _ ih =>
    exact ih.trans ((frames _ _ _ allowed actual).trans (environmentFrames _ _))

theorem lift_schedule {image scope env tick before events out}
    (run : @LinkedSchedule Image image scope env tick before events out) (fpcr : BitVec 32) :
    FramedSchedule image env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed live site fetch _ safe _ ih =>
    exact .cons allowed rfl live site fetch rfl rfl safe ih

theorem referenceWithFPCR {base : Address} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ pairedBound ∧ Result c out := by
  obtain ⟨out, events, execution, bound, result, _⟩ := bls_simple_swu.equal.referenceAndSafety c env
  exact ⟨out, events, lift_schedule execution fpcr, bound, result⟩

theorem pairedWithFPCR {base : Address} {a b : Invocation base}
    (left : a.Environment) (right : b.Environment) (same : SamePublic a.cpu b.cpu)
    (leftFPCR rightFPCR : BitVec 32) :
    ∃ u v events, FramedSchedule (imageAt base) left modelStep (modelEnvironment left) 0
        ⟨a.cpu, leftFPCR⟩ events ⟨u, leftFPCR⟩ ∧
      FramedSchedule (imageAt base) right modelStep (modelEnvironment right) 0
        ⟨b.cpu, rightFPCR⟩ events ⟨v, rightFPCR⟩ ∧
      events.length ≤ pairedBound ∧ Result a u ∧ Result b v := by
  obtain ⟨_, _, events, bounded, pa, pb, va, vb⟩ := paired_serial a b same
  obtain ⟨u, runA, resultA, _⟩ := realize a left pa va (path_platform pa)
  obtain ⟨v, runB, resultB, _⟩ := realize b right pb vb (path_platform pb)
  exact ⟨u, v, events, lift_schedule runA leftFPCR, lift_schedule runB rightFPCR, bounded, resultA, resultB⟩

#print axioms FramedSchedule.preservesFPCR
#print axioms lift_schedule
#print axioms referenceWithFPCR
#print axioms pairedWithFPCR

end Crypto.BlsSimpleSwu.ARM64
