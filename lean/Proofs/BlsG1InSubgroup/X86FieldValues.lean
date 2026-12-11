import Proofs.BlsG1InSubgroup.X86FieldRun
import Proofs.BlsG1InSubgroup.X86ScalarPrefix
import Reference.BlsFpSqrt

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsG1Double (Operation)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 16000

inductive Slot where
  | work (offset : Val)
  | input (offset : Val)
  | beta
  deriving DecidableEq

def FieldAddress.slot (o : FieldAddress) : Slot :=
  match o with
  | .stack off _ => .work off
  | .point off => .input off
  | .beta => .beta

def FieldAddress.aligned (o : FieldAddress) : Prop :=
  o.fixedWindow ∧ match o with
  | .stack off _ => off.toNat % 48 = 0
  | _ => True

theorem field_aligned (i : Fin 10) :
    (fieldOperands i).1.aligned ∧ (fieldOperands i).2.1.aligned ∧ (fieldOperands i).2.2.aligned := by
  fin_cases i <;> simp [fieldOperands,FieldAddress.aligned,FieldAddress.fixedWindow]

private theorem output_slot (site : Fin 10) :
    ((fieldOperands site).2.2.slot = .work (BitVec.ofNat 64 (outputOffset site))) ∧
      outputOffset site % 48 = 0 ∧ outputOffset site < 2^64 := by
  fin_cases site <;> decide +kernel

private theorem field_distinct {o : FieldAddress} {site : Fin 10} (fit : o.aligned)
    (different : o.slot ≠ (fieldOperands site).2.2.slot) : o.separateOutput (outputOffset site) := by
  cases o with
  | beta => trivial
  | point _ => trivial
  | stack off len =>
    obtain ⟨work,mod,size⟩ := output_slot site
    rw [work] at different
    have ne : off.toNat ≠ outputOffset site := by
      intro h
      apply different
      simp only [FieldAddress.slot, Slot.work.injEq]
      apply BitVec.eq_of_toNat_eq
      rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt size]
    have div := fit.2
    change off.toNat % 48 = 0 at div
    change off.toNat + 48 ≤ outputOffset site ∨ outputOffset site + 48 ≤ off.toNat
    omega

private theorem same_operand {a b : FieldAddress} {base : Val} {s : Cpu} (h : a.slot = b.slot) :
    a.value base s = b.value base s := by
  cases a <;> cases b <;> simp_all [FieldAddress.slot,FieldAddress.value]

abbrev Values := Slot → Option Fp

def setSlot (values : Values) (slot : Slot) (value : Fp) : Values :=
  fun q => if q = slot then some value else values q

def Realizes (base : Val) (s : Cpu) (known : Values) : Prop :=
  ∀ o : FieldAddress, o.aligned → ∀ a, known o.slot = some a → fieldValue (byteView s.mem) (o.value base s) = fromFp a

private theorem canonical_fp (a : Fp) : fromFp a < Crypto.BlsFpNeg.modulus := a.lt
theorem Realizes.bound {base : Val} {s : Cpu} {values : Values} (known : Realizes base s values)
    {o : FieldAddress} {a : Fp} (aligned : o.aligned) (found : values o.slot = some a) :
    fieldValue (byteView s.mem) (o.value base s) < Crypto.BlsFpNeg.modulus :=
  (known o aligned a found).symm ▸ canonical_fp a

private theorem same_place {adx : Bool} {base : Val} {c : Invocation adx base}
    {site : Fin 10} {op : Operation} {s t : Cpu} (done : WrapperFieldEffect c site op s t)
    (o : FieldAddress) : o.value base t = o.value base s := by
  have point : t.regs.get .rbx = s.regs.get .rbx := done.saved 0
  cases o <;> simp only [FieldAddress.value,done.stack,point]

theorem stored_stage {adx : Bool} {base : Val} {c : Invocation adx base}
    {site : Fin 10} {op : Operation} {s t : Cpu} {values : Values} {l r : Fp}
    (stage : AtField c site s) (image : FieldImage c) (known : Realizes base s values)
    (done : WrapperFieldEffect c site op s t)
    (left : values (fieldOperands site).1.slot = some l)
    (right : values (fieldOperands site).2.1.slot = some r) :
    Realizes base t (setSlot values (fieldOperands site).2.2.slot (op.field l r)) := by
  have ⟨leftFit,rightFit,resultFit⟩ := field_aligned site
  have lhs := known _ leftFit l left
  have rhs := known _ rightFit r right
  have produced := done.value
  rw [lhs,rhs,← Operation.field_residue] at produced
  intro o fit a found
  rw [same_place done]
  by_cases slot : o.slot = (fieldOperands site).2.2.slot
  · simp only [setSlot,if_pos slot,Option.some.injEq] at found
    rw [same_operand slot,← found]
    exact produced
  · simp only [setSlot,if_neg slot] at found
    have ⟨valid,_,outsideSpill⟩ := o.window_resources c stage.stack stage.point image.beta fit.1
    have outsideResult := field_operand_apart c site o fit.1 (field_distinct fit slot) stage.stack stage.point
    have entered := field_entry adx site base s stage.live stage.pc (c.field_pc site)
    have spill := (field_stack stage.stack entered).1
    change fieldSpill (fieldEntry adx site s) = _ at spill
    have bytes := read_field_agree (o.value base s) valid (fun p inside => done.frame p
      (fun h => outsideSpill _ ⟨spill ▸ h,inside⟩) (fun h => outsideResult _ ⟨h,inside⟩))
    unfold fieldValue
    rw [bytes]
    exact known o fit a found

#print axioms stored_stage

end Crypto.BlsG1InSubgroup.X86_64
