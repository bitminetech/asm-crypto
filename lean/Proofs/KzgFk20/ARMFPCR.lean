import Proofs.KzgExtendedCells.ARMFPCR
import Proofs.KzgFk20.ARMEqual
import Models.ARM64CallFrame

namespace Crypto.Kzg.Fk20.ARM64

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

inductive FramedSchedule {I : Type} (image : I → Arm64.Program) {scope : BorrowScope}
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

theorem FramedSchedule.preservesFPCR {I : Type} {image scope env step advance tick before events out}
    (frames : HardwareFPCRFrames step)
    (environmentFrames : ∀ tick before, (advance tick before).fpcr = before.fpcr)
    (run : @FramedSchedule I image scope env step advance tick before events out) :
    out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | cons allowed _ _ _ _ actual _ _ _ ih =>
    exact ih.trans ((frames _ _ _ allowed actual).trans (environmentFrames _ _))

theorem lift_schedule {I : Type} {image scope env tick before events out}
    (run : @LinkedSchedule I image scope env tick before events out) (fpcr : BitVec 32) :
    FramedSchedule image env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed live site fetch _ safe _ ih =>
    exact .cons allowed rfl live site fetch rfl rfl safe ih


def FramedExecution {base : Address} (c : Call base) (env : c.Environment) (events : Events)
    (out : Arm64.State) : Prop :=
  ∃ front mid tail u t, ∃ (a : Session.Admission c.rom c.world c.side c.setup c.cpu)
    (h : Session.Entered c.rom c.world c.side c.cpu env front u),
    events = (front ++ mid) ++ tail ∧
    FramedSchedule (imageAt c.world.base) env.schedule modelStep (modelEnvironment env.schedule)
      0 ⟨c.cpu, env.fpcr⟩ front ⟨u, env.fpcr⟩ ∧
    Crypto.Kzg.ExtendedCells.ARM64.Execution (h.job a).call (h.job a).child mid t ∧
    (h.job a).child.fpcr = env.fpcr ∧
    FramedSchedule (Session.programs c.world.base) env.schedule modelStep (modelEnvironment env.schedule)
      (front ++ mid).length ⟨t, env.fpcr⟩ tail ⟨out, env.fpcr⟩

theorem execution_framed {base : Address} {c : Call base} {env : c.Environment} {events : Events}
    {out : Arm64.State} (run : Execution c env events out) : FramedExecution c env events out := by
  obtain ⟨_,fs,t,rfl,⟨⟨front,mid,u,a,h,rfl,p⟩⟩,q⟩ := run
  exact ⟨front,mid,fs,u,t,a,h,rfl,lift_schedule h.path env.fpcr,p.run,rfl,lift_schedule q env.fpcr⟩

theorem referenceWithFPCR {base : Address} (c : Call base) (env : c.Environment) :
    ∃ out events, FramedExecution c env events out ∧ events.length ≤ Session.instructionBound ∧
      ScheduledResult c out := by
  obtain ⟨out, events, execution, bound, result, _⟩ := kzg_fk20.equal.referenceAndSafety c env
  exact ⟨out, events, execution_framed execution, bound, result⟩

#print axioms execution_framed
#print axioms referenceWithFPCR

end Crypto.Kzg.Fk20.ARM64
