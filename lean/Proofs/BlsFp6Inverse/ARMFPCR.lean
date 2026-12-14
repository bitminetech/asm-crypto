import Proofs.BlsFp2MulStandard.ARMTrace
import Proofs.BlsFp2AddStandard.ARMFPCR
import Proofs.BlsFp2SubStandard.ARMFPCR
import Proofs.BlsFp2SquareStandard.ARMFPCR
import Proofs.BlsFp2Inverse.ARMFPCR
import Proofs.BlsFp6Inverse.ARMLinked
import Proofs.BlsFp2MulNrStandard.ARMFPCR
import Proofs.Ed25519PointEncode.ARM64FPCRCode
import Models.ARM64CallFrame

namespace Crypto.BlsFp6Inverse.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (scalarFPCRNeutral)

open Crypto.Poly1305 (Word)
abbrev FramedCPU := Crypto.ARM64.CallFrame.State

open Crypto.BlsFp2MulNrStandard.ARM64 (framedStep framedAmbient)

def neutralFPCR (op : Arm64.Instr) : Bool :=
  scalarFPCRNeutral op || decide (op = .nop)

def allNeutralFPCR (program : Arm64.Program) : Bool :=
  (List.range program.code.length).all fun offset =>
    ((program.readWordOff offset).bind Arm64.decode).all neutralFPCR

private theorem scalar_from_base (bytes : List (Array UInt8)) (a b : Word) :
    allNeutralFPCR (Crypto.Poly1305.ARM64.routineImage bytes a) =
      allNeutralFPCR (Crypto.Poly1305.ARM64.routineImage bytes b) := rfl

private theorem neutral_of_fetch {program : Arm64.Program} {pc : Word} {op : Arm64.Instr}
    (allNeutral : allNeutralFPCR program = true) (fetched : program.fetch pc = some op) :
    neutralFPCR op = true := by
  unfold Arm64.Program.fetch at fetched
  split at fetched
  next => contradiction
  next =>
    let offset := (pc - program.base).toNat
    have inside : offset < program.code.length := by
      by_contra! past
      have absent : program.code.drop offset = [] := List.drop_eq_nil_iff.mpr past
      unfold Arm64.Program.readWordOff at fetched
      split at fetched
      · contradiction
      · change (match program.code.drop offset with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode = some op at fetched
        rw [absent] at fetched
        contradiction
    have checked := List.all_eq_true.mp allNeutral offset (List.mem_range.mpr inside)
    change ((program.readWordOff offset).bind Arm64.decode).all neutralFPCR = true at checked
    rw [fetched] at checked
    exact checked

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt localInstruction)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar)

private theorem scalar_neutral {p : Arm64.Program} (h : allFetchesScalar p = true) :
    allNeutralFPCR p = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have e := List.all_eq_true.mp h i hi
  change ((p.readWordOff i).bind Arm64.decode).all scalarFPCRNeutral = true at e
  change ((p.readWordOff i).bind Arm64.decode).all neutralFPCR = true
  cases eq : (p.readWordOff i).bind Arm64.decode with
  | none => rfl
  | some op =>
    rw [eq] at e
    change scalarFPCRNeutral op = true at e
    change neutralFPCR op = true
    simp only [neutralFPCR, e, Bool.true_or]

private theorem straight_neutral {image : Word → Arm64.Program} {off : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine image off ops = true) {i : Nat} (fromStart : off ≤ i)
    (within : i < off + 4 * ops.length) (aligned : i % 4 = off % 4) :
    (decodeAt image i).all neutralFPCR = true := by
  induction ops generalizing off with
  | nil => simp at within; omega
  | cons op rest ih =>
    simp only [checkStraightLine, Bool.and_eq_true] at checked
    by_cases here : i = off
    · rw [here, (of_decide_eq_true checked.1.1.1).1]
      change neutralFPCR op = true
      unfold neutralFPCR scalarFPCRNeutral
      simp only [checked.1.1.2, Bool.true_or]
    · simp only [List.length_cons] at within
      exact ih checked.2 (by omega) (by omega) (by omega)

set_option maxRecDepth 30000 in
private theorem multiply_neutral (base : Word) :
    allNeutralFPCR (Crypto.BlsFp2MulStandard.ARM64.image base) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  have size : (Crypto.BlsFp2MulStandard.ARM64.image base).code.length = 4720 := by
    change (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code.length = 4720
    decide +kernel
  rw [size] at bound
  change (decodeAt Crypto.BlsFp2MulStandard.ARM64.image i).all neutralFPCR = true
  by_cases aligned : i % 4 = 0
  · exact straight_neutral Crypto.BlsFp2MulStandard.ARM64.image_decodes (by omega)
      (by rw [Crypto.BlsFp2MulStandard.ARM64.exact_code.2]; omega) aligned
  · unfold decodeAt Arm64.Program.readWordOff
    rw [if_pos aligned]
    rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem linkedScalar (base : Word) (routine : Image) :
    allNeutralFPCR (imageAt base routine) = true := by
  cases routine with
  | wrapper =>
    change allNeutralFPCR (Crypto.Poly1305.ARM64.routineImage arm64Instructions base) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | multiply => exact multiply_neutral (childBase base arm64MulDelta)
  | add i => exact scalar_neutral (Crypto.BlsFp2AddStandard.ARM64.linkedScalar (childBase base arm64AddDelta) i)
  | subtract i => exact scalar_neutral (Crypto.BlsFp2SubStandard.ARM64.linkedScalar (childBase base arm64SubDelta) i)
  | square i => exact scalar_neutral (Crypto.BlsFp2SquareStandard.ARM64.linkedScalar (childBase base arm64SquareDelta) i)
  | nonresidue i => exact scalar_neutral (Crypto.BlsFp2MulNrStandard.ARM64.linkedScalar (childBase base arm64NonresidueDelta) i)
  | inverse i => exact Crypto.BlsFp2Inverse.ARM64.linkedScalar (childBase base arm64InverseDelta) i

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Image} {op : Arm64.Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (imageAt base routine).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (imageAt base routine).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = execute op (ambient tick s).cpu)
      (tail : FramedSchedule base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Arm64.Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule base env hardware ambient tick s obs out)
    (frames : ∀ op before after, neutralFPCR op = true → hardware op before after → after.fpcr = before.fpcr) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs routine op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (neutral_of_fetch (linkedScalar base routine) site) effect).trans
      (ambientFrames tick s))

theorem scheduledFPCR {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

#print axioms FramedSchedule.preservesFPCR
#print axioms scheduledFPCR

end Crypto.BlsFp6Inverse.ARM64
