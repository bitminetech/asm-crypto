import Proofs.BlsFp6Inverse.ARMSquare
import Proofs.BlsFp6Inverse.ARMAddSub
import Proofs.BlsFp6Inverse.ARMNonresidue
import Proofs.BlsFp2Square.ARMEqual

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor trace_of_public_for)

def childBound : Operation → Nat
  | .square _ => Crypto.BlsFp2Square.ARM64.stepCount
  | .multiply .. => Crypto.BlsFp2Mul.ARM64.code.length
  | .add .. => Crypto.BlsFp2Add.ARM64.code.length
  | .subtract .. => Crypto.BlsFp2Sub.ARM64.code.length
  | .nonresidue _ => 101
  | .inverse _ => Crypto.BlsFp2Inverse.ARM64.instructionBound

def supported (site : Site) : Bool :=
  decide (site.operation.firstInput.group ≠ .result) &&
    site.operation.secondInput.all (fun a => decide (a.group ≠ .result)) &&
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

private theorem nr_count {base : Address} {s : State} {trace : Crypto.BlsFp2MulNr.ARM64.Trace}
    (route : Crypto.BlsFp2MulNr.ARM64.Route base s trace) : (trace.events s).length = 101 := by
  simp only [Crypto.BlsFp2MulNr.ARM64.Trace.events, List.length_append, List.length_singleton,
    route.start.event_count, route.subPath.event_count, route.args.event_count,
    route.addPath.event_count, route.finish.event_count]
  decide +kernel

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 18000 in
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
    have useA : a.group ≠ .result := by simpa [supported, Operation.firstInput, Operation.secondInput] using legal
    obtain ⟨e, one, obsL⟩ := square_run c i a left ctxL useA readyL.first
    obtain ⟨f, two, obsR⟩ := square_run d i a right ctxR useA readyR.first
    have same : Crypto.BlsFp2Square.ARM64.SamePublic s t :=
      ⟨samePc, sameSP, arg1 a rfl, arg0 (.work i) rfl, sameLR⟩
    have shared := Crypto.BlsFp2Square.ARM64.public_trace
      (square_invocation c i a left ctxL useA readyL.first)
      (square_invocation d i a right ctxR useA readyR.first) same obsL obsR
    exact ⟨_, _, e, (Crypto.BlsFp2Square.ARM64.call_length obsL).le, one, shared.symm ▸ two⟩
  | multiply a b =>
    have access : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using legal
    obtain ⟨e, one, obsL⟩ := multiply_run c i a b left ctxL access.1 access.2 readyL.first (readyL.second b rfl)
    obtain ⟨f, two, obsR⟩ := multiply_run d i a b right ctxR access.1 access.2 readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 (.work i) rfl) (arg1 a rfl) (arg2 b rfl) sameLR
    have shared := Crypto.BlsFp2Mul.ARM64.public_trace obsL obsR same
    exact ⟨_, _, e, obsL.event_count.le, one, shared.symm ▸ two⟩
  | add a b =>
    have access : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using legal
    obtain ⟨e, one, obsL⟩ := add_run c i a b left ctxL access.1 access.2 readyL.first (readyL.second b rfl)
    obtain ⟨f, two, obsR⟩ := add_run d i a b right ctxR access.1 access.2 readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 (.work i) rfl) (arg1 a rfl) (arg2 b rfl) sameLR
    have shared := trace_of_public_for obsL obsR same (by decide +kernel)
    exact ⟨_, _, e, obsL.event_count.le, one, shared.symm ▸ two⟩
  | subtract a b =>
    have access : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using legal
    obtain ⟨e, one, obsL⟩ := subtract_run c i a b left ctxL access.1 access.2 readyL.first (readyL.second b rfl)
    obtain ⟨f, two, obsR⟩ := subtract_run d i a b right ctxR access.1 access.2 readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 (.work i) rfl) (arg1 a rfl) (arg2 b rfl) sameLR
    have shared := trace_of_public_for obsL obsR same (by decide +kernel)
    exact ⟨_, _, e, obsL.event_count.le, one, shared.symm ▸ two⟩
  | nonresidue a =>
    have useA : a.group ≠ .result := by simpa [supported, Operation.firstInput, Operation.secondInput] using legal
    obtain ⟨e, obsL, grantL, one⟩ := nonresidue_run c i a ctxL left useA readyL.first
    obtain ⟨f, obsR, grantR, two⟩ := nonresidue_run d i a ctxR right useA readyR.first
    have same : Crypto.BlsFp2MulNr.ARM64.SamePublic s t :=
      ⟨samePc, sameSP, arg1 a rfl, arg0 (.work i) rfl, sameLR⟩
    have eq := Crypto.BlsFp2MulNr.ARM64.public_trace same grantL.boundary grantR.boundary grantL.copy
      grantR.copy grantL.returning grantR.returning grantL.aligned grantR.aligned
      (beq_iff_eq.mp grantL.returning.align) (beq_iff_eq.mp grantR.returning.align)
      grantL.write grantR.write obsL obsR
    exact ⟨_, _, e.events s, (nr_count obsL).le, one, eq.symm ▸ two⟩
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
