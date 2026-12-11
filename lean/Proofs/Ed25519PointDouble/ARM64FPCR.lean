import Proofs.Ed25519PointDouble.ARM64Equal
import Proofs.Ed25519PointEncode.ARM64FPCRCode
import Models.ARM64CallFrame

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode scalarOfFetch scalarFPCRNeutral)

abbrev FramedCPU := Crypto.ARM64.CallFrame.State

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem linkedScalar (base : Word) (routine : Option Operation) :
    allFetchesScalar (image base routine) = true := by
  cases routine with
  | none =>
    rw [allFetchesScalar_usesCode (image base none) (image 0#64 none) rfl]
    decide +kernel
  | some op =>
    cases op with
    | multiply => exact Crypto.Ed25519.PointEncode.ARM64.multiplyAllScalar (childBase base .multiply)
    | add =>
      rw [allFetchesScalar_usesCode (image base (some .add)) (image 0#64 (some .add)) rfl]
      decide +kernel
    | sub =>
      rw [allFetchesScalar_usesCode (image base (some .sub)) (image 0#64 (some .sub)) rfl]
      decide +kernel

def FrameScalarFPCR (hardware : Instr → FramedCPU → FramedCPU → Prop) : Prop :=
  ∀ op before after, scalarFPCRNeutral op = true → hardware op before after → after.fpcr = before.fpcr

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Option Operation} {op : Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (image base routine).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (image base routine).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = execute op (ambient tick s).cpu)
      (tail : FramedSchedule base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule base env hardware ambient tick s obs out)
    (frames : FrameScalarFPCR hardware) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs routine op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (scalarOfFetch (linkedScalar base routine) site) effect).trans
      (ambientFrames tick s))

def framedStep (op : Instr) (s next : FramedCPU) : Prop :=
  next = ⟨execute op s.cpu, s.fpcr⟩

def framedAmbient {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) : FramedCPU :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

theorem scheduledFPCR {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : LinkedSchedule (image base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

theorem resultWithFPCR {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out obs, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ obs ⟨out, fpcr⟩ ∧ obs.length ≤ 1440 ∧ Result c out := by
  obtain ⟨out, obs, path, bound, result, _⟩ := actual_result c env
  exact ⟨out, obs, scheduledFPCR path fpcr, bound, result⟩

#print axioms resultWithFPCR
#print axioms FramedSchedule.preservesFPCR

end Crypto.Ed25519.PointDouble.ARM64
