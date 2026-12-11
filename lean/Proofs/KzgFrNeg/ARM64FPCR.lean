import Proofs.KzgFrNeg.ARM64Equal
import Models.ARM64CallFrame

namespace Crypto.KzgFrNeg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (ScheduledExecution localInstruction)
open Crypto.ChaCha20.ARM64 (execute)

abbrev FramedCPU := Crypto.ARM64.CallFrame.State

/-- Correspondence for the FPCR field absent from the imported CPU state.
    The leaf admits the scalar instruction forms checked by its decoder. -/
def HardwareFPCRFrames (step : Arm64.Instr → FramedCPU → FramedCPU → Prop) : Prop :=
  ∀ i before after, localInstruction i = true → step i before after → after.fpcr = before.fpcr

def modelStep (i : Arm64.Instr) (before after : FramedCPU) : Prop :=
  after = ⟨execute i before.cpu, before.fpcr⟩

def modelEnvironment {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) : FramedCPU :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

inductive FramedExecution (img : Arm64.Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (step : Arm64.Instr → FramedCPU → FramedCPU → Prop)
    (advance : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil tick s : FramedExecution img env step advance tick s [] s
  | cons {tick before after out i tail}
      (scalar : localInstruction i = true)
      (ambient : (advance tick before).cpu = env.advance tick before.cpu)
      (live : (advance tick before).cpu.status = .Running)
      (fetch : img.fetchMem (advance tick before).cpu.mem (advance tick before).cpu.pc = some i)
      (actual : step i (advance tick before) after)
      (model : after.cpu = execute i (advance tick before).cpu)
      (rest : FramedExecution img env step advance (tick + 1) after tail out) :
      FramedExecution img env step advance tick before
        (instructionObservation i (advance tick before).cpu :: tail) out

theorem FramedExecution.preservesFPCR {img scope env step advance tick before events out}
    (frames : HardwareFPCRFrames step)
    (environmentFrames : ∀ tick before, (advance tick before).fpcr = before.fpcr)
    (run : @FramedExecution img scope env step advance tick before events out) :
    out.fpcr = before.fpcr := by
  induction run with
  | nil => rfl
  | cons scalar _ _ _ actual _ _ ih =>
    exact ih.trans ((frames _ _ _ scalar actual).trans (environmentFrames _ _))

theorem framed_schedule {img scope env tick before events out}
    (run : @ScheduledExecution img scope env tick before events out) (fpcr : BitVec 32) :
    FramedExecution img env modelStep (modelEnvironment env) tick ⟨before, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step scalar live fetch _ _ _ ih => exact .cons scalar rfl live fetch rfl rfl ih

theorem referenceWithFPCR {base : Address} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution (image base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ 22 ∧ NegResult c out := by
  obtain ⟨out, events, execution, bound, result, _⟩ := kzg_fr_neg.equal.referenceAndSafety c env
  exact ⟨out, events, framed_schedule execution fpcr, bound, result⟩

end Crypto.KzgFrNeg.ARM64
