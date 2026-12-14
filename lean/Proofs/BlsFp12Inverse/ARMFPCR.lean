import Proofs.BlsFp6Inverse.ARMFPCR
import Proofs.BlsFp6MulStandard.ARMFPCR
import Proofs.BlsFp6SubStandard.ARMFPCR
import Proofs.BlsFp6MulVStandard.ARMFPCR
import Proofs.BlsFp12Inverse.ARMLinked

namespace Crypto.BlsFp12Inverse.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (scalarFPCRNeutral)

open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Inverse.ARM64 (childBase)
set_option maxRecDepth 18000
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

set_option maxHeartbeats 10000000 in
theorem linkedScalar (base : Word) (routine : Image) :
    allNeutralFPCR (imageAt base routine) = true := by
  cases routine with
  | wrapper =>
    change allNeutralFPCR (Crypto.Poly1305.ARM64.routineImage arm64Instructions base) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | multiply i => exact BlsFp6MulStandard.ARM64.linkedScalar (childBase base arm64MulDelta) i
  | inverse i => exact BlsFp6Inverse.ARM64.linkedScalar (childBase base arm64InverseDelta) i
  | subtract i => exact scalar_neutral (BlsFp6SubStandard.ARM64.linkedScalar (subBase base) i)
  | rotate i => exact scalar_neutral (BlsFp6MulVStandard.ARM64.linkedScalar (rotateBase base) i)
  | negate =>
    change allNeutralFPCR (BlsFp6NegStandard.ARM64.program (negBase base)) = true
    unfold BlsFp6NegStandard.ARM64.program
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

end Crypto.BlsFp12Inverse.ARM64
