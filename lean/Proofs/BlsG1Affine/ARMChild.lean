import Proofs.BlsG1Affine.ARMMultiply
import Proofs.BlsG1Affine.Canonical

namespace Crypto.BlsG1Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported

def childBound : Operation → Nat
  | .multiply .. => 456
  | .inverse _ => Crypto.BlsFpInverse.ARM64.Standard.instructionBound

def supported (site : Site) : Bool :=
  decide (site.output.buffer ≠ .input) && (
  decide (site.operation.firstInput.buffer ≠ .output) &&
    site.operation.secondInput.all (fun a => decide (a.buffer ≠ .output)) &&
    (match site.operation with | .inverse _ => site == inverseSite | .multiply a b => decide (site.output ≠ a ∧ site.output ≠ b)))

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

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 18000 in
theorem child_pair {base : Address} (c d : Invocation base) {s t : State} {off : Nat}
    (site : Site) (left : Entered base c.cpu s site off) (right : Entered base d.cpu t site off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (readyL : Ready (layout c.cpu) s.mem site) (readyR : Ready (layout d.cpu) t.mem site)
    (sameLayout : layout c.cpu = layout d.cpu) (legal : supported site = true) :
    ∃ a b events, events.length ≤ childBound site.operation ∧
      ChildResult base c.cpu s a site events ∧ ChildResult base d.cpu t b site events := by
  have permissions := legal
  rw [supported, Bool.and_eq_true] at permissions
  have writable := of_decide_eq_true permissions.1
  have readings := permissions.2
  rcases site with ⟨output, op⟩
  cases op with
  | multiply a b =>
    have facts : (a.buffer ≠ .output ∧ b.buffer ≠ .output) ∧ (output ≠ a ∧ output ≠ b) := by
      simpa [Operation.firstInput, Operation.secondInput] using readings
    obtain ⟨access, apart⟩ := facts
    exact multiply_pair c d output a b left right ctxL ctxR writable access.1 access.2 apart.1 apart.2
      (readyL.second b rfl) (readyR.second b rfl) sameLayout
  | inverse a =>
    have exactSite : (⟨output, Operation.inverse a⟩ : Site) = inverseSite := by
      simp only [Bool.and_eq_true, beq_iff_eq] at readings
      exact readings.2
    have ia : output = .temporary 0 := congrArg Site.output exactSite
    have aa : a = .input 2 := Operation.inverse.inj (congrArg Site.operation exactSite)
    subst output
    subst a
    exact inverse_pair c d left right ctxL ctxR readyL.first readyR.first sameLayout

end Crypto.BlsG1Affine.ARM64
