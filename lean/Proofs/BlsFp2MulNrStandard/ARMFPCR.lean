import Proofs.BlsFp2MulNrStandard.ARMResult
import Proofs.Ed25519PointEncode.ARM64FPCRCode
import Models.ARM64CallFrame

namespace Crypto.BlsFp2MulNrStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode scalarOfFetch scalarFPCRNeutral)

abbrev FramedCPU := Crypto.ARM64.CallFrame.State

private theorem scalar_from_base (bytes : List (Array UInt8)) (a b : Word) :
    allFetchesScalar (Crypto.Poly1305.ARM64.routineImage bytes a) =
      allFetchesScalar (Crypto.Poly1305.ARM64.routineImage bytes b) :=
  allFetchesScalar_usesCode _ _ rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem linkedScalar (base : Word) (routine : Segment) :
    allFetchesScalar (program base routine) = true := by
  cases routine with
  | wrapper =>
    rw [allFetchesScalar_usesCode (program base .wrapper) (program 0#64 .wrapper) rfl]
    decide +kernel
  | sub =>
    change allFetchesScalar
      (Crypto.Poly1305.ARM64.routineImage Crypto.BlsFpSub.StandardImage.arm64Instructions (scalarBase base false)) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | add =>
    change allFetchesScalar
      (Crypto.Poly1305.ARM64.routineImage Crypto.BlsFpAdd.StandardImage.arm64Instructions (scalarBase base true)) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel

def FrameScalarFPCR (hardware : Instr → FramedCPU → FramedCPU → Prop) : Prop :=
  ∀ op before after, scalarFPCRNeutral op = true → hardware op before after → after.fpcr = before.fpcr

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Segment} {op : Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (program base routine).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (program base routine).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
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
    {tick s obs out} (path : LinkedSchedule (program base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

theorem resultWithFPCR {base : Word} (c : Call base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out obs, FramedSchedule base env framedStep (framedAmbient env) 0
      ⟨c.cpu, fpcr⟩ obs ⟨out, fpcr⟩ ∧ Result c out := by
  obtain ⟨r, _, out, _, path, result, _, _, _⟩ := ambient_result c env
  exact ⟨out, r.observations, scheduledFPCR path fpcr, result⟩

#print axioms resultWithFPCR
#print axioms FramedSchedule.preservesFPCR

end Crypto.BlsFp2MulNrStandard.ARM64
