import Proofs.BlsMiller.ARMLinked
import Proofs.BlsFp2AddStandard.ARMFPCR
import Proofs.BlsFp2SubStandard.ARMFPCR
import Proofs.BlsFp2SquareStandard.ARMFPCR
import Proofs.BlsFp2MulFpStandard.ARMFPCR
import Proofs.BlsFp2MulStandard.ARMRegisters

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 24000000

namespace Crypto.BlsMiller.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar scalarOfFetch scalarFPCRNeutral)

/-- The Miller scan and copy loops use integer condition branches.
    The G2 selection loop uses compare-and-branch and its image ends in NOP padding. -/
def neutral (op : Instr) : Bool :=
  scalarFPCRNeutral op || match op with
  | .bCond .. | .cbz .. | .nop => true
  | _ => false

def checkedCode (program : Program) : Bool :=
  (List.range program.code.length).all fun offset =>
    ((program.readWordOff offset).bind Arm64.decode).all neutral

theorem checkedCode_usesCode (a b : Program) (same : a.code = b.code) :
    checkedCode a = checkedCode b := by
  unfold checkedCode Program.readWordOff
  rw [same]

theorem neutral_of_fetch {prog : Program} {pc : Word} {op : Instr}
    (scalar : checkedCode prog = true) (fetched : prog.fetch pc = some op) :
    neutral op = true := by
  unfold Program.fetch at fetched
  split at fetched
  next => contradiction
  next =>
    let offset := (pc - prog.base).toNat
    have inside : offset < prog.code.length := by
      by_contra! past
      have absent : prog.code.drop offset = [] := List.drop_eq_nil_iff.mpr past
      unfold Program.readWordOff at fetched
      split at fetched
      · contradiction
      · change (match prog.code.drop offset with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode = some op at fetched
        rw [absent] at fetched
        contradiction
    have checked := List.all_eq_true.mp scalar offset (List.mem_range.mpr inside)
    change ((prog.readWordOff offset).bind Arm64.decode).all neutral = true at checked
    rw [fetched] at checked
    exact checked


def Scalar (p : Program) := ∀ {addr op}, p.fetch addr = some op → neutral op = true

theorem scalar_checked {p : Program} (ok : checkedCode p = true) : Scalar p :=
  fun h => neutral_of_fetch ok h

theorem scalar_child {p : Program} (h : allFetchesScalar p = true) : Scalar p := by
  intro addr op site
  simp only [neutral,scalarOfFetch h site,Bool.true_or]

theorem doubling_scalar (base : Word) : Scalar (BlsG2Double.ARM64.program base) := by
  apply scalar_checked
  rw [checkedCode_usesCode (BlsG2Double.ARM64.program base) (BlsG2Double.ARM64.program 0#64) rfl]
  decide +kernel

theorem addition_scalar (base : Word) : Scalar (BlsG2Add.ARM64.program base) := by
  apply scalar_checked
  rw [checkedCode_usesCode (BlsG2Add.ARM64.program base) (BlsG2Add.ARM64.program 0#64) rfl]
  decide +kernel

theorem doubleWrapper_scalar (base : Word) : Scalar (BlsMillerDouble.ARM64.program base) := by
  apply scalar_checked
  rw [checkedCode_usesCode (BlsMillerDouble.ARM64.program base) (BlsMillerDouble.ARM64.program 0#64) rfl]
  decide +kernel

theorem addWrapper_scalar (base : Word) : Scalar (BlsMillerAdd.ARM64.program base) := by
  apply scalar_checked
  rw [checkedCode_usesCode (BlsMillerAdd.ARM64.program base) (BlsMillerAdd.ARM64.program 0#64) rfl]
  decide +kernel

theorem negate_scalar (base : Word) : Scalar (BlsFp2NegStandard.ARM64.program base) := by
  apply scalar_checked
  rw [checkedCode_usesCode (BlsFp2NegStandard.ARM64.program base) (BlsFp2NegStandard.ARM64.program 0#64) rfl]
  decide +kernel

theorem double_scalar (base : Word) (i : BlsG2Double.ARM64.Image) : Scalar (i.program base) := by
  cases i with
  | wrapper => exact doubling_scalar _
  | add => exact scalar_child (BlsFp2AddStandard.ARM64.linkedScalar (BlsG2Double.ARM64.addBase base) .wrapper)
  | sub => exact scalar_child (BlsFp2SubStandard.ARM64.linkedScalar (BlsG2Double.ARM64.subBase base) .wrapper)
  | mul => exact scalar_child (BlsFp2MulStandard.ARM64.scalar_fetches _)
  | square => exact scalar_child (BlsFp2SquareStandard.ARM64.linkedScalar (BlsG2Double.ARM64.squareBase base) .wrapper)
  | squareAdd => exact scalar_child (BlsFp2SquareStandard.ARM64.linkedScalar (BlsG2Double.ARM64.squareBase base) .addition)
  | squareSub => exact scalar_child (BlsFp2SquareStandard.ARM64.linkedScalar (BlsG2Double.ARM64.squareBase base) .subtract)
  | squareMul => exact scalar_child (BlsFp2SquareStandard.ARM64.linkedScalar (BlsG2Double.ARM64.squareBase base) .multiply)

theorem image_scalar (k : Bool) (base : Word) (i : Image k) : Scalar (program k base i) := by
  cases i with
  | main =>
    cases k
    · exact doubleWrapper_scalar _
    · exact addWrapper_scalar _
  | addition _ i => exact scalar_child (BlsFp2AddStandard.ARM64.linkedScalar (anchor k base .add) i)
  | subtract i => exact scalar_child (BlsFp2SubStandard.ARM64.linkedScalar (anchor k base .sub) i)
  | scale i => exact scalar_child (BlsFp2MulFpStandard.ARM64.linkedScalar (anchor k base .scaleX) i)
  | neg => exact negate_scalar _
  | multiply => exact scalar_child (BlsFp2MulStandard.ARM64.scalar_fetches _)
  | square i => exact scalar_child (BlsFp2SquareStandard.ARM64.linkedScalar (anchor k base .square) i)
  | sum _ i =>
    cases i with
    | wrapper => exact addition_scalar _
    | child j => exact double_scalar (BlsG2Add.ARM64.doubleBase (sumAnchor base)) j

abbrev FramedCPU := Crypto.ARM64.CallFrame.State

def FrameScalarFPCR (hardware : Instr → FramedCPU → FramedCPU → Prop) : Prop :=
  ∀ op before after, neutral op = true → hardware op before after → after.fpcr = before.fpcr

inductive FramedSchedule (k : Bool) (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule k base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Image k} {op : Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (program k base routine).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (program k base routine).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = Crypto.ChaCha20.ARM64.execute op (ambient tick s).cpu)
      (tail : FramedSchedule k base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule k base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {k : Bool} {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule k base env hardware ambient tick s obs out)
    (frames : FrameScalarFPCR hardware) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs routine op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (image_scalar k base routine site) effect).trans
      (ambientFrames tick s))

def framedStep (op : Instr) (s next : FramedCPU) : Prop :=
  next = ⟨Crypto.ChaCha20.ARM64.execute op s.cpu, s.fpcr⟩

def framedAmbient {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) : FramedCPU :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

theorem scheduledFPCR {k : Bool} {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : LinkedSchedule (program k base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule k base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

#print axioms checkedCode_usesCode
#print axioms neutral_of_fetch
#print axioms scalar_checked
#print axioms scalar_child
#print axioms doubling_scalar
#print axioms addition_scalar
#print axioms doubleWrapper_scalar
#print axioms addWrapper_scalar
#print axioms negate_scalar
#print axioms double_scalar
#print axioms image_scalar
#print axioms FramedSchedule.preservesFPCR
#print axioms scheduledFPCR

end Crypto.BlsMiller.ARM64
