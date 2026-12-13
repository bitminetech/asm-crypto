import Proofs.BlsG2Affine.ARMSquare
import Proofs.BlsG2Affine.Canonical
import Proofs.BlsFp2SquareStandard.ARMEqual

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)

def childBound : Operation → Nat
  | .square _ => Crypto.BlsFp2SquareStandard.ARM64.stepCount
  | .multiply .. => Crypto.BlsFp2MulStandard.ARM64.code.length
  | .inverse _ => Crypto.BlsFp2Inverse.ARM64.instructionBound

def supported (site : Site) : Bool :=
  decide (site.output.buffer ≠ .input) && (
  decide (site.operation.firstInput.buffer ≠ .output) &&
    site.operation.secondInput.all (fun a => decide (a.buffer ≠ .output)) &&
    (match site.operation with
      | .inverse _ => site == inverseSite
      | .square a => decide (site.destination ≠ a)
      | .multiply a b => decide (site.destination ≠ a) && decide (site.destination ≠ b)))

theorem supported_writable {site : Site} (accepted : supported site = true) :
    site.output.buffer ≠ .input := by
  rw [supported, Bool.and_eq_true] at accepted
  exact of_decide_eq_true accepted.1

theorem supported_plan : stages.all (fun stage => supported stage.1) = true := by decide +kernel

structure Ready (l : Layout) (m : Arm64.Memory) (site : Site) : Prop where
  first : reduced (read l m site.operation.firstInput)
  second : ∀ b, site.operation.secondInput = some b → reduced (read l m b)

theorem Ready.of_initialized {l : Layout} {m : Arm64.Memory} {written : List Operand} {site : Site}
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
    (∀ op, site.nativeArguments[0]? = some op → s.readReg64 .x0 = t.readReg64 .x0) ∧
    (∀ op, site.nativeArguments[1]? = some op → s.readReg64 .x1 = t.readReg64 .x1) ∧
    (∀ op, site.nativeArguments[2]? = some op → s.readReg64 .x2 = t.readReg64 .x2) := by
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

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 18000 in
theorem child_pair {base : Address} (c d : Invocation base) {s t : State} {off : Nat}
    (site : Site) (left : Entered base c.cpu s site off) (right : Entered base d.cpu t site off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (readyL : Ready (layout c.cpu) s.mem site) (readyR : Ready (layout d.cpu) t.mem site)
    (sameLayout : layout c.cpu = layout d.cpu) (legal : supported site = true) :
    ∃ a b events, events.length ≤ childBound site.operation ∧
      ChildResult base c.cpu s a {site with output := site.destination} events ∧
      ChildResult base d.cpu t b {site with output := site.destination} events := by
  obtain ⟨samePc, sameSP, sameLR, arg0, arg1, arg2⟩ := bothArgs left right sameLayout
  have permissions := legal
  rw [supported, Bool.and_eq_true] at permissions
  have writable := of_decide_eq_true permissions.1
  have readings := permissions.2
  rcases site with ⟨output, op⟩
  cases op with
  | square a =>
    let dest := (⟨output, .square a⟩ : Site).destination
    have fields : a.buffer ≠ .output ∧ dest ≠ a := by
      simpa [Operation.firstInput, Operation.secondInput, dest] using readings
    obtain ⟨e, one, obsL⟩ := square_run c output a left ctxL fields.1 writable fields.2 readyL.first
    obtain ⟨f, two, obsR⟩ := square_run d output a right ctxR fields.1 writable fields.2 readyR.first
    have same : Crypto.BlsFp2SquareStandard.ARM64.SamePublic s t :=
      ⟨samePc, sameSP, arg0 a rfl, arg1 dest rfl, sameLR⟩
    have shared := Crypto.BlsFp2SquareStandard.ARM64.public_trace
      (square_invocation c output a left ctxL fields.1 writable fields.2 readyL.first)
      (square_invocation d output a right ctxR fields.1 writable fields.2 readyR.first) same obsL obsR
    exact ⟨_, _, e, (Crypto.BlsFp2SquareStandard.ARM64.call_length obsL).le, one, shared.symm ▸ two⟩
  | multiply a b =>
    let dest := (⟨output, .multiply a b⟩ : Site).destination
    have fields : (a.buffer ≠ .output ∧ b.buffer ≠ .output) ∧ (dest ≠ a ∧ dest ≠ b) := by
      simpa [Operation.firstInput, Operation.secondInput, dest] using readings
    obtain ⟨u, e, one, obsL⟩ :=
      multiply_run c output a b left ctxL fields.1.1 fields.1.2 writable fields.2.1 fields.2.2
        readyL.first (readyL.second b rfl)
    obtain ⟨v, f, two, obsR⟩ :=
      multiply_run d output a b right ctxR fields.1.1 fields.1.2 writable fields.2.1 fields.2.2
        readyR.first (readyR.second b rfl)
    have same := binary_public samePc sameSP (arg0 a rfl) (arg1 b rfl) (arg2 dest rfl) sameLR
    have view_same (sc tc : BorrowScope) :
        PublicRegisters (publicArgsFor 16 false) (Crypto.BlsFp12Mul.ARM64.view sc s)
          (Crypto.BlsFp12Mul.ARM64.view tc t) := by
      exact ⟨samePc, sameSP, fun r h => by
        simpa only [Crypto.BlsFp12Mul.ARM64.view_reg] using same.values r h⟩
    have shared := Crypto.BlsFp2MulStandard.ARM64.public_trace obsL obsR (view_same _ _)
    exact ⟨u, v, e, (by rw [obsL.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]; exact Nat.le_refl _), one, shared.symm ▸ two⟩
  | inverse a =>
    have exactSite : (⟨output, Operation.inverse a⟩ : Site) = inverseSite := by
      simp only [Bool.and_eq_true, beq_iff_eq] at readings
      exact readings.2
    have ia : output = .temporary 0 := congrArg Site.output exactSite
    have aa : a = .input 2 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst output
    subst a
    exact inverse_pair c d left right ctxL ctxR readyL.first readyR.first sameLayout

end Crypto.BlsG2Affine.ARM64
