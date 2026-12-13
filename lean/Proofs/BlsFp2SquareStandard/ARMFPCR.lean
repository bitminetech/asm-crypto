import Proofs.BlsFp2SquareStandard.ARMLinked
import Proofs.BlsFp2MulNrStandard.ARMFPCR
import Proofs.Ed25519PointEncode.ARM64FPCRCode
import Models.ARM64CallFrame

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode scalarOfFetch scalarFPCRNeutral)

open Crypto.Poly1305 (Word)
abbrev FramedCPU := Crypto.ARM64.CallFrame.State

open Crypto.BlsFp2MulNrStandard.ARM64 (FrameScalarFPCR framedStep framedAmbient)

private theorem scalar_from_base (bytes : List (Array UInt8)) (a b : Word) :
    allFetchesScalar (Crypto.Poly1305.ARM64.routineImage bytes a) =
      allFetchesScalar (Crypto.Poly1305.ARM64.routineImage bytes b) :=
  allFetchesScalar_usesCode _ _ rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem linkedScalar (base : Word) (routine : Image) :
    allFetchesScalar (routine.program base) = true := by
  cases routine with
  | wrapper =>
    change allFetchesScalar (Crypto.Poly1305.ARM64.routineImage Image.arm64Instructions base) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | addition =>
    change allFetchesScalar (Crypto.Poly1305.ARM64.routineImage Crypto.BlsFpAdd.StandardImage.arm64Instructions _) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | subtract =>
    change allFetchesScalar (Crypto.Poly1305.ARM64.routineImage Crypto.BlsFpSub.StandardImage.arm64Instructions _) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | multiply =>
    change allFetchesScalar (Crypto.Poly1305.ARM64.routineImage Crypto.BlsFpMul.Standard.arm64Instructions _) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Image} {op : Arm64.Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (routine.program base).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (routine.program base).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = execute op (ambient tick s).cpu)
      (tail : FramedSchedule base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule base env hardware ambient tick s obs out)
    (frames : FrameScalarFPCR hardware) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs routine op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (scalarOfFetch (linkedScalar base routine) site) effect).trans
      (ambientFrames tick s))

theorem scheduledFPCR {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : Crypto.ARM64.Linked.LinkedSchedule (Image.program · base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

#print axioms FramedSchedule.preservesFPCR
#print axioms scheduledFPCR

end Crypto.BlsFp2SquareStandard.ARM64
