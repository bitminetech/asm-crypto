import Proofs.BlsFp2Inverse.RISCVMulStage
import Proofs.BlsFp2Inverse.RISCVInverseStage
import Proofs.BlsFpMul.RISCVStandardTrace

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length)
open Crypto.BlsFp2Inverse.ARM64 (valueAt)
open Crypto.BlsFpNeg (modulus)

def operationBound : Operation → Nat
  | .multiply => mulCode.length
  | .add => addCode.length
  | .inverse => Crypto.BlsFpInverse.RISCV64.Standard.instructionBound
  | .negate => negCode.length

def siteBound (site : Site) : Nat := 4 + operationBound site.operation

def Both {base : Addr} (c d : Invocation base) (site : Site) (s t : CPU) : Prop :=
  ∃ outS outT trace, trace.length ≤ siteBound site ∧
    Native c s trace outS ∧ Native d t trace outT ∧ Stage c site s outS ∧ Stage d site t outT

theorem head_bound (site : Site) (s : CPU) : (headTrace site s).length ≤ 4 := by
  rw [headTrace, observations_length, List.length_append]
  cases site <;> decide +kernel

private theorem site_count (site : Site) (s : CPU) (rest : List (List Access))
    (length : rest.length ≤ operationBound site.operation) :
    (headTrace site s ++ rest).length ≤ siteBound site := by
  rw [List.length_append]
  exact Nat.add_le_add (head_bound site s) length

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact congrArg (_ :: ·) (ih (op.step s))

theorem binary_public {base : Addr} {c d : Invocation base} {site : Site} {s t : CPU}
    (kind : site.operation = .multiply ∨ site.operation = .add)
    (publicInputs : Public c.cpu d.cpu) (a : Ready c site s) (b : Ready d site t) :
    Crypto.BlsFpAdd.RISCV64.Standard.EntryPublic (entered site s) (entered site t) := by
  have ra := child_registers site base a.pointers a.pc
  have rb := child_registers site base b.pointers b.pc
  have pa := binary_operands kind ra
  have pb := binary_operands kind rb
  exact ⟨ra.pc.trans rb.pc.symm,
    by rw [show (entered site s).reg 10#5 = _ from pa.left,
      show (entered site t).reg 10#5 = _ from pb.left, publicInputs.layout],
    by rw [show (entered site s).reg 11#5 = _ from pa.right,
      show (entered site t).reg 11#5 = _ from pb.right, publicInputs.layout],
    by rw [show (entered site s).reg 12#5 = _ from pa.result,
      show (entered site t).reg 12#5 = _ from pb.result, publicInputs.layout],
    ra.link.trans rb.link.symm,
    pa.stack.trans ((congrArg Layout.temporary publicInputs.layout).trans pb.stack.symm)⟩

theorem paired_mul {base : Addr} {c d : Invocation base} {site : Site} {s t : CPU}
    (kind : site.operation = .multiply) (publicInputs : Public c.cpu d.cpu)
    (a : Ready c site s) (b : Ready d site t)
    (rightS : valueAt (layout c.cpu) s.mem (rightSlot site) < modulus)
    (rightT : valueAt (layout d.cpu) t.mem (rightSlot site) < modulus) :
    Both c d site s t := by
  have address := binary_public (.inl kind) publicInputs a b
  have child : observations mulCode (entered site s) = observations mulCode (entered site t) := by
    rw [mulCode, observations_core, observations_core]
    apply Crypto.BlsFpMul.RISCV64.StandardCall.public_trace
    refine ⟨address.pc, ?_⟩
    intro r member
    simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
    · exact address.link
    · exact address.stack
    · exact address.left
    · exact address.right
    · exact address.output
  obtain ⟨pathS, stageS⟩ := multiply_stage site kind a rightS
  obtain ⟨pathT, stageT⟩ := multiply_stage site kind b rightT
  have leading := setup_public site a.pc b.pc
  rw [mulTrace, ← show headTrace site s = headTrace site t from leading, ← child] at pathT
  refine ⟨_, _, _, ?_, pathS, pathT, stageS, stageT⟩
  apply site_count
  rw [observations_length, kind]
  exact Nat.le_refl _

theorem paired_add {base : Addr} {c d : Invocation base} {s t : CPU} (publicInputs : Public c.cpu d.cpu)
    (a : Ready c .norm s) (b : Ready d .norm t)
    (leftS : valueAt (layout c.cpu) s.mem (.temporary 0) < modulus)
    (rightS : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus)
    (leftT : valueAt (layout d.cpu) t.mem (.temporary 0) < modulus)
    (rightT : valueAt (layout d.cpu) t.mem (.temporary 48) < modulus) :
    Both c d .norm s t := by
  have identical := Crypto.BlsFpAdd.RISCV64.Standard.entry_public (binary_public (.inr rfl) publicInputs a b)
  have setup := setup_public .norm a.pc b.pc
  obtain ⟨pathS, resultS⟩ := add_stage a leftS rightS
  obtain ⟨pathT, resultT⟩ := add_stage b leftT rightT
  rw [addTrace, ← show headTrace .norm s = headTrace .norm t from setup, ← identical] at pathT
  exact ⟨_, _, _, site_count _ _ _ (Nat.le_of_eq (observations_length _ _)), pathS, pathT, resultS, resultT⟩

theorem paired_inv {base : Addr} {c d : Invocation base} {s t : CPU} (publicInputs : Public c.cpu d.cpu)
    (a : Ready c .invertNorm s) (b : Ready d .invertNorm t)
    (normS : valueAt (layout c.cpu) s.mem (.output 0) < modulus)
    (normT : valueAt (layout d.cpu) t.mem (.output 0) < modulus) :
    Both c d .invertNorm s t := by
  obtain ⟨leadingS, ctxS, regsS⟩ := start_site a
  obtain ⟨leadingT, ctxT, regsT⟩ := start_site b
  have atS := inverse_at a.pointers a.pc (inverse_canonical regsS normS)
  have atT := inverse_at b.pointers b.pc (inverse_canonical regsT normT)
  let invS := inverseInvocation c (entered .invertNorm s) atS ctxS
  let invT := inverseInvocation d (entered .invertNorm t) atT ctxT
  have same : Crypto.BlsFpInverse.RISCV64.Standard.SamePublic invS invT := by
    constructor
    · exact atS.stack.trans ((congrArg Layout.temporary publicInputs.layout).trans atT.stack.symm)
    · exact atS.read.trans ((congrArg Layout.output publicInputs.layout).trans atT.read.symm)
    · exact atS.write.trans ((congrArg Layout.temporary publicInputs.layout).trans atT.write.symm)
    · exact atS.link.trans atT.link.symm
  obtain ⟨outS, outT, child, limit, invRunS, invRunT⟩ := Crypto.BlsFpInverse.RISCV64.Standard.paired same
  have equalSetup := setup_public .invertNorm a.pc b.pc
  rw [← equalSetup] at leadingT
  exact ⟨outS, outT, _, site_count _ _ child limit,
    .append leadingS (.inverse ctxS atS invRunS), .append leadingT (.inverse ctxT atT invRunT),
    finish_inverse a ctxS atS regsS invRunS, finish_inverse b ctxT atT regsT invRunT⟩

theorem paired_neg {base : Addr} {c d : Invocation base} {s t : CPU} (publicInputs : Public c.cpu d.cpu)
    (a : Ready c .imag s) (b : Ready d .imag t)
    (vS : valueAt (layout c.cpu) s.mem (.temporary 48) < modulus)
    (vT : valueAt (layout d.cpu) t.mem (.temporary 48) < modulus) :
    Both c d .imag s t := by
  have aReg := child_registers .imag base a.pointers a.pc
  have bReg := child_registers .imag base b.pointers b.pc
  have leftA : (entered .imag s).reg 10#5 = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using aReg.sources
  have leftB : (entered .imag t).reg 10#5 = ((Slot.temporary 48).area (layout d.cpu)).base := by
    simpa [Site.sources] using bReg.sources
  have dstA : (entered .imag s).reg 11#5 = ((Slot.output 48).area (layout c.cpu)).base := aReg.dest
  have dstB : (entered .imag t).reg 11#5 = ((Slot.output 48).area (layout d.cpu)).base := bReg.dest
  have addresses : Crypto.BlsFpNeg.RISCV64.Standard.Actual.EntryPublic (entered .imag s) (entered .imag t) :=
    ⟨aReg.pc.trans bReg.pc.symm, by rw [leftA, leftB, publicInputs.layout],
      by rw [dstA, dstB, publicInputs.layout], aReg.link.trans bReg.link.symm,
      aReg.stack.trans ((congrArg Layout.temporary publicInputs.layout).trans bReg.stack.symm)⟩
  have same := Crypto.BlsFpNeg.RISCV64.Standard.Actual.entry_public addresses
  have setup := setup_public .imag a.pc b.pc
  obtain ⟨pathS, resultS⟩ := negate_stage a vS
  obtain ⟨pathT, resultT⟩ := negate_stage b vT
  rw [negTrace, ← show headTrace .imag s = headTrace .imag t from setup, ← same] at pathT
  exact ⟨_, _, _, site_count _ _ _ (Nat.le_of_eq (observations_length _ _)), pathS, pathT, resultS, resultT⟩

end Crypto.BlsFp2Inverse.RISCV64
