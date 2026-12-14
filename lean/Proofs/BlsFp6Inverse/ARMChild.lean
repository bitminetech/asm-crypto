import Proofs.BlsFp6Inverse.ARMSquare
import Proofs.BlsFp6Inverse.ARMAddSub
import Proofs.BlsFp6Inverse.ARMNonresidue
import Proofs.BlsFp2SquareStandard.ARMEqual
import Proofs.BlsFp2AddStandard.ARMEqual
import Proofs.BlsFp2SubStandard.ARMEqual
import Proofs.BlsFp2MulNrStandard.ARMEqual
import Proofs.BlsFp2MulStandard.ARMTrace

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)

def childBound : Operation → Nat
  | .square _ => Crypto.BlsFp2SquareStandard.ARM64.stepCount
  | .multiply .. => Crypto.BlsFp2MulStandard.ARM64.code.length
  | .add .. => Crypto.BlsFp2AddStandard.ARM64.stepCount
  | .subtract .. => Crypto.BlsFp2SubStandard.ARM64.stepCount
  | .nonresidue _ => Crypto.BlsFp2MulNrStandard.ARM64.stepCount
  | .inverse _ => Crypto.BlsFp2Inverse.ARM64.instructionBound

def supported (site : Site) : Bool :=
  site.disjoint &&
    (match site.operation with | .inverse _ => site == inverseSite | _ => true)

theorem supported_plan : stages.all (fun stage => supported stage.1) = true := by decide +kernel

structure Ready (l : Layout) (m : Arm64.Memory) (site : Site) : Prop where
  first : reduced (read l m site.operation.firstInput)
  second : ∀ b, site.operation.secondInput = some b → reduced (read l m b)

theorem Ready.of_initialized {l : Layout} {m : Arm64.Memory} {written : List (Fin 8)} {site : Site}
    (reduced : ReducedMemory (read l) m written)
    (readyA : site.operation.firstInput.initialized written = true)
    (readyB : site.operation.secondInput.all (Operand.initialized written) = true) :
    Ready l m site :=
  ⟨reduced.ready site.operation.firstInput readyA, fun b present =>
    reduced.ready b (by simpa only [present, Option.all_some] using readyB)⟩

private theorem bothArgs {base : Address} {s t left right : State} {site : Site} {off : Nat}
    (a : Entered base left s site off) (b : Entered base right t site off)
    (sameLayout : layout left = layout right) :
    s.pc = t.pc ∧ s.sp = t.sp ∧ s.readReg64 .lr = t.readReg64 .lr ∧
    (∀ op, site.arguments[0]? = some op → s.readReg64 .x0 = t.readReg64 .x0) ∧
    (∀ op, site.arguments[1]? = some op → s.readReg64 .x1 = t.readReg64 .x1) ∧
    (∀ op, site.arguments[2]? = some op → s.readReg64 .x2 = t.readReg64 .x2) := by
  refine ⟨a.pc.trans b.pc.symm, ?_, a.link.trans b.link.symm, ?_, ?_, ?_⟩
  · rw [a.pointers.work, b.pointers.work, sameLayout]
  · intro op index
    rw [a.argument0 op index, b.argument0 op index, sameLayout]
  · intro op index
    rw [a.argument1 op index, b.argument1 op index, sameLayout]
  · intro op index
    rw [a.argument2 op index, b.argument2 op index, sameLayout]

private theorem binary_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (x2 : s.readReg64 .x2 = t.readReg64 .x2) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters (publicArgsFor 16 false) s t := by
  refine ⟨pc, sp, ?_⟩
  intro r eligible
  change r ∈ ([0, 1, 2, 30] : List (BitVec 5)) at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact x2
  · exact lr

private theorem unary_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (x0 : s.readReg64 .x0 = t.readReg64 .x0) (x1 : s.readReg64 .x1 = t.readReg64 .x1)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    PublicRegisters Crypto.BlsFp2MulNrStandard.ARM64.publicEntry s t := by
  refine ⟨pc, sp, ?_⟩
  intro r eligible
  change r ∈ ([0, 1, 30] : List (BitVec 5)) at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact lr

theorem child_pair {base : Address} (c d : Invocation base) {s t : State} {off : Nat}
    (site : Site) (left : Entered base c.cpu s site off) (right : Entered base d.cpu t site off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (readyL : Ready (layout c.cpu) s.mem site) (readyR : Ready (layout d.cpu) t.mem site)
    (sameLayout : layout c.cpu = layout d.cpu) (legal : supported site = true) :
    ∃ a b events, events.length ≤ childBound site.operation ∧
      ChildResult base c.cpu s a site events ∧ ChildResult base d.cpu t b site events := by
  obtain ⟨samePc, sameSP, sameLR, arg0, arg1, arg2⟩ := bothArgs left right sameLayout
  rcases site with ⟨i, op⟩
  cases op with
  | square a =>
    have useA : Operand.work i ≠ a := by simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using legal
    obtain ⟨e, one, obsL⟩ := square_run c i a left ctxL useA readyL.first
    obtain ⟨f, two, obsR⟩ := square_run d i a right ctxR useA readyR.first
    have same : Crypto.BlsFp2SquareStandard.ARM64.SamePublic s t :=
      ⟨samePc, sameSP, arg0 a rfl, arg1 (.work i) rfl, sameLR⟩
    have shared := Crypto.BlsFp2SquareStandard.ARM64.public_trace
      (square_invocation c i a left ctxL useA readyL.first)
      (square_invocation d i a right ctxR useA readyR.first) same obsL obsR
    exact ⟨_, _, e, (Crypto.BlsFp2SquareStandard.ARM64.call_length obsL).le, one, shared.symm ▸ two⟩
  | multiply a b =>
    have access : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using legal
    obtain ⟨e, one, obsL⟩ := multiply_run c i a b left ctxL access.1 access.2 readyL.first (readyL.second b rfl)
    obtain ⟨f, two, obsR⟩ := multiply_run d i a b right ctxR access.1 access.2 readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 a rfl) (arg1 b rfl) (arg2 (.work i) rfl) sameLR
    have shared := Crypto.BlsFp2MulStandard.ARM64.public_trace obsL obsR same
    exact ⟨_, _, e, obsL.event_count.le, one, shared.symm ▸ two⟩
  | add a b =>
    have access : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using legal
    obtain ⟨r, one⟩ := add.execution c i a b left ctxL access.1 access.2 readyL.first (readyL.second b rfl)
    obtain ⟨q, two⟩ := add.execution d i a b right ctxR access.1 access.2 readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 a rfl) (arg1 b rfl) (arg2 (.work i) rfl) sameLR
    have shared := Crypto.BlsFp2AddStandard.ARM64.paired_trace r q same
    exact ⟨_, _, r.observations, r.count.le, one, shared.symm ▸ two⟩
  | subtract a b =>
    have access : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using legal
    obtain ⟨r, one⟩ := sub.execution c i a b left ctxL access.1 access.2 readyL.first (readyL.second b rfl)
    obtain ⟨q, two⟩ := sub.execution d i a b right ctxR access.1 access.2 readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 a rfl) (arg1 b rfl) (arg2 (.work i) rfl) sameLR
    have shared := Crypto.BlsFp2SubStandard.ARM64.paired_trace r q same
    exact ⟨_, _, r.observations, r.count.le, one, shared.symm ▸ two⟩
  | nonresidue a =>
    have useA : Operand.work i ≠ a := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using legal
    obtain ⟨r, one⟩ := nr.execution c i a left ctxL useA readyL.first
    obtain ⟨q, two⟩ := nr.execution d i a right ctxR useA readyR.first
    have same := unary_public samePc sameSP (arg0 a rfl) (arg1 (.work i) rfl) sameLR
    have shared := Crypto.BlsFp2MulNrStandard.ARM64.paired_trace r q same
    exact ⟨_, _, r.observations, r.count.le, one, shared.symm ▸ two⟩
  | inverse a =>
    have exactSite : (⟨i, Operation.inverse a⟩ : Site) = inverseSite := by
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at legal
      exact legal.2
    have ia : i = 4 := congrArg Site.output exactSite
    have aa : a = .work 3 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst i
    subst a
    exact inverse_pair c d left right ctxL ctxR readyL.first readyR.first sameLayout

end Crypto.BlsFp6Inverse.ARM64
