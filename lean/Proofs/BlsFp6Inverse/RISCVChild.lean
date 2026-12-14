import Proofs.BlsFp6Inverse.RISCVStages
import Proofs.BlsFp6Inverse.RISCVAdd
import Proofs.BlsFp6Inverse.RISCVSub
import Proofs.BlsFp6Inverse.RISCVNonresidue
import Proofs.BlsFp6Inverse.RISCVMulChild
import Proofs.BlsFp2SquareStandard.RISCVEqual
import Proofs.BlsFp2MulStandard.RISCVEqual

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.AES128CTR.RISCV64 (observations_length)

def childBound : Operation → Nat
  | .square _ => BlsFp2SquareStandard.RISCV64.traceCount
  | .multiply .. => BlsFp2MulStandard.RISCV64.traceCount
  | .add .. => BlsFp2AddStandard.RISCV64.stepCount
  | .subtract .. => BlsFp2SubStandard.RISCV64.stepCount
  | .nonresidue _ => BlsFp2MulNrStandard.RISCV64.stepCount
  | .inverse _ => BlsFp2Inverse.RISCV64.instructionBound

private theorem add_public {a b : Addr} (eq : a = b) (x : BlsFp2AddStandard.RISCV64.Resources a)
    (y : BlsFp2AddStandard.RISCV64.Resources b) (same : BlsFp2AddStandard.RISCV64.SamePublic x.cpu y.cpu) :
    BlsFp2AddStandard.RISCV64.trace x.cpu = BlsFp2AddStandard.RISCV64.trace y.cpu := by
  cases eq
  exact BlsFp2AddStandard.RISCV64.public_trace x y same

private theorem sub_public {a b : Addr} (eq : a = b) (x : BlsFp2SubStandard.RISCV64.Resources a)
    (y : BlsFp2SubStandard.RISCV64.Resources b) (same : BlsFp2SubStandard.RISCV64.SamePublic x.cpu y.cpu) :
    BlsFp2SubStandard.RISCV64.trace x.cpu = BlsFp2SubStandard.RISCV64.trace y.cpu := by
  cases eq
  exact BlsFp2SubStandard.RISCV64.public_trace x y same

private theorem mulnr_public {a b : Addr} (eq : a = b) (x : BlsFp2MulNrStandard.RISCV64.Resources a)
    (y : BlsFp2MulNrStandard.RISCV64.Resources b) (same : BlsFp2MulNrStandard.RISCV64.SamePublic x.cpu y.cpu) :
    BlsFp2MulNrStandard.RISCV64.trace x.cpu = BlsFp2MulNrStandard.RISCV64.trace y.cpu := by
  cases eq
  exact BlsFp2MulNrStandard.RISCV64.public_trace x y same

private theorem equal_entry {c d s t : CPU} {site : Site} {off : Nat}
    (a : Entered c s site off) (b : Entered d t site off)
    (pc : c.pc = d.pc) (equal : layout c = layout d) :
    s.pc = t.pc ∧ s.reg 2#5 = t.reg 2#5 ∧ s.reg 1#5 = t.reg 1#5 ∧
    (∀ p, site.arguments[0]? = some p → s.reg 10#5 = t.reg 10#5) ∧
    (∀ p, site.arguments[1]? = some p → s.reg 11#5 = t.reg 11#5) ∧
    (∀ p, site.arguments[2]? = some p → s.reg 12#5 = t.reg 12#5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.pc, b.pc, anchor, anchor, pc]
  · rw [a.pointers.work, b.pointers.work, equal]
  · rw [a.link, b.link, pc]
  · intro p found; rw [a.argument0 p found, b.argument0 p found, equal]
  · intro p found; rw [a.argument1 p found, b.argument1 p found, equal]
  · intro p found; rw [a.argument2 p found, b.argument2 p found, equal]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem child_pair : ChildPair childBound := by
  intro base c d site off s t left right ctxL ctxR readyL readyR pc equal member allowed even
  have both := equal_entry left right pc equal
  rcases site with ⟨i, op⟩
  cases op with
  | square a =>
    have fresh : Operand.work i ≠ a := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    obtain ⟨x, y, doneL, doneR⟩ := square_pair c d i a left right ctxL ctxR even fresh
      readyL.first readyR.first pc equal
    exact ⟨x, y, _, (BlsFp2SquareStandard.RISCV64.trace_count _).le, doneL, doneR⟩
  | multiply a b =>
    have fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    obtain ⟨x, y, doneL, doneR⟩ := multiply_pair c d i a b left right ctxL ctxR even fresh.1 fresh.2
      readyL.first (readyL.second b rfl) readyR.first (readyR.second b rfl) pc equal
    exact ⟨x, y, _, (BlsFp2MulStandard.RISCV64.trace_count _).le, doneL, doneR⟩
  | add a b =>
    have fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    let x := Add.invocation c ctxL i a b left even fresh readyL.first (readyL.second b rfl)
    let y := Add.invocation d ctxR i a b right even fresh readyR.first (readyR.second b rfl)
    have same : BlsFp2AddStandard.RISCV64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.1, both.2.2.2.1 a rfl,
       both.2.2.2.2.1 b rfl, both.2.2.2.2.2 (.work i) rfl⟩
    have traces := add_public (congrArg (fun z => z + BitVec.ofInt 64 riscvAddDelta) pc) x y same
    have one := Add.execute c ctxL i a b left even fresh readyL.first (readyL.second b rfl)
    have two := Add.execute d ctxR i a b right even fresh readyR.first (readyR.second b rfl)
    change BlsFp2AddStandard.RISCV64.trace s = BlsFp2AddStandard.RISCV64.trace t at traces
    exact ⟨_, _, _, (BlsFp2AddStandard.RISCV64.trace_size s).le, one, traces.symm ▸ two⟩
  | subtract a b =>
    have fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    let x := Sub.invocation c ctxL i a b left even fresh readyL.first (readyL.second b rfl)
    let y := Sub.invocation d ctxR i a b right even fresh readyR.first (readyR.second b rfl)
    have same : BlsFp2SubStandard.RISCV64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.1, both.2.2.2.1 a rfl,
       both.2.2.2.2.1 b rfl, both.2.2.2.2.2 (.work i) rfl⟩
    have traces := sub_public (congrArg (fun z => z + BitVec.ofInt 64 riscvSubDelta) pc) x y same
    have one := Sub.execute c ctxL i a b left even fresh readyL.first (readyL.second b rfl)
    have two := Sub.execute d ctxR i a b right even fresh readyR.first (readyR.second b rfl)
    change BlsFp2SubStandard.RISCV64.trace s = BlsFp2SubStandard.RISCV64.trace t at traces
    exact ⟨_, _, _, (BlsFp2SubStandard.RISCV64.trace_size s).le, one, traces.symm ▸ two⟩
  | nonresidue a =>
    have fresh : Operand.work i ≠ a := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    let x := Nonresidue.invocation c ctxL i a left even fresh readyL.first
    let y := Nonresidue.invocation d ctxR i a right even fresh readyR.first
    have same : BlsFp2MulNrStandard.RISCV64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.1, both.2.2.2.1 a rfl,
       both.2.2.2.1 a rfl, both.2.2.2.2.1 (.work i) rfl⟩
    have traces := mulnr_public (congrArg (fun z => z + BitVec.ofInt 64 riscvNonresidueDelta) pc) x y same
    have one := Nonresidue.execute c ctxL i a left even fresh readyL.first
    have two := Nonresidue.execute d ctxR i a right even fresh readyR.first
    change BlsFp2MulNrStandard.RISCV64.trace s = BlsFp2MulNrStandard.RISCV64.trace t at traces
    exact ⟨_, _, _, (BlsFp2MulNrStandard.RISCV64.trace_size s).le, one, traces.symm ▸ two⟩
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR even readyL.first readyR.first pc equal

end Crypto.BlsFp6Inverse.RISCV64
