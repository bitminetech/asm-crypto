import Proofs.Ed25519PointEncode.ARM64Equal
import Models.ARM64CallFrame

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

abbrev FramedCPU := Crypto.ARM64.CallFrame.State

/-- An implementation of the missing FPCR field must preserve its value on
the scalar instructions that the encoder fetches. -/
def HardwareFPCRFrames (step : Instr → FramedCPU → FramedCPU → Prop) : Prop :=
  ∀ op before after, scalarFPCRNeutral op = true → step op before after → after.fpcr = before.fpcr

/-- The extended trace projects each hardware instruction to the same imported
fetch/evaluation and projects each environment action to the caller's schedule. -/
inductive FramedExecution (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Instr → FramedCPU → FramedCPU → Prop)
    (environment : Nat → FramedCPU → FramedCPU)
    : Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedExecution base env hardware environment tick s [] s
  | step {tick} {s one out} {seen} {program : Program} {op : Instr}
      (selected : Executable base program)
      (neutral : scalarFPCRNeutral op = true)
      (ambient : (environment tick s).cpu = env.advance tick s.cpu)
      (live : (environment tick s).cpu.status = .Running)
      (fetched : program.fetchMem (environment tick s).cpu.mem (environment tick s).cpu.pc = some op)
      (actual : hardware op (environment tick s) one)
      (model : one.cpu = execute op (environment tick s).cpu)
      (tail : FramedExecution base env hardware environment (tick + 1) one seen out) :
      FramedExecution base env hardware environment tick s
        (instructionObservation op (environment tick s).cpu :: seen) out

theorem FramedExecution.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Instr → FramedCPU → FramedCPU → Prop} {environment : Nat → FramedCPU → FramedCPU}
    {tick : Nat} {s out : FramedCPU} {seen : List InstructionObservation}
    (frames : HardwareFPCRFrames hardware)
    (ambientFrames : ∀ n st, (environment n st).fpcr = st.fpcr)
    (path : FramedExecution base env hardware environment tick s seen out) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s one out seen program op _ neutral _ _ _ actual _ _ ih =>
    exact ih.trans ((frames op _ _ neutral actual).trans (ambientFrames tick s))

def framedModelStep (op : Instr) (s t : FramedCPU) : Prop :=
  t = ⟨execute op s.cpu, s.fpcr⟩

def framedModelEnvironment {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) : FramedCPU :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

theorem NativePath.framed {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s out : State} {seen : List InstructionObservation}
    (path : NativePath base env tick s seen out) (fpcr : BitVec 32) :
    FramedExecution base env framedModelStep (framedModelEnvironment env) tick ⟨s, fpcr⟩ seen ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step selected _ neutral live fetched _ _ _ ih =>
    exact .step selected neutral rfl live fetched rfl rfl ih

theorem referenceWithFPCR {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out events, FramedExecution base env framedModelStep (framedModelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧
      events.length ≤ instructionBound ∧ ReferenceResult c out ∧
      ∀ e ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, events, path, bound, result, rights⟩ := actual_reference c env
  exact ⟨out, events, path.framed fpcr, bound, result, rights⟩

end Crypto.Ed25519.PointEncode.ARM64
