import Proofs.BlsG2Affine.X86Stages
import Proofs.BlsG2Affine.X86Multiply
import Proofs.BlsG2Affine.X86Square
import Proofs.BlsFp2Square.X86Equal
import Proofs.BlsFp2Mul.X86Equal

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

def childBound : Operation → Nat
  | .square _ => BlsFp2Square.X86_64.traceCount
  | .multiply .. => BlsFp2Mul.X86_64.traceCount
  | .inverse _ => BlsFp2Inverse.X86_64.instructionBound

private theorem mul_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2Mul.X86_64.Invocation a) (t : BlsFp2Mul.X86_64.Invocation b)
    (same : BlsFp2Mul.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2Mul.X86_64.CallObservation s.cpu s.authority e)
    (tail : BlsFp2Mul.X86_64.CallObservation t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2Mul.X86_64.public_trace s t same head tail

private theorem square_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2Square.X86_64.Invocation a) (t : BlsFp2Square.X86_64.Invocation b)
    (same : BlsFp2Square.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2Square.X86_64.CallObservation s.cpu s.authority e)
    (tail : BlsFp2Square.X86_64.CallObservation t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2Square.X86_64.public_trace s t same head tail

private theorem equal_entry {c d s t : Cpu} {site : Site} {off : Nat}
    (a : Entered c s site off) (b : Entered d t site off)
    (pc : c.rip = d.rip) (equal : layout c = layout d) :
    s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp ∧
    s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp) ∧
    (∀ p, site.arguments[0]? = some p → s.regs.get .rdi = t.regs.get .rdi) ∧
    (∀ p, site.arguments[1]? = some p → s.regs.get .rsi = t.regs.get .rsi) ∧
    (∀ p, site.arguments[2]? = some p → s.regs.get .rdx = t.regs.get .rdx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.pc, b.pc, pc]
  · rw [a.sp, b.sp, equal]
  · rw [a.continuation, b.continuation, pc]
  · intro p found; rw [a.arg0 p found, b.arg0 p found, equal]
  · intro p found; rw [a.arg1 p found, b.arg1 p found, equal]
  · intro p found; rw [a.arg2 p found, b.arg2 p found, equal]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11500000 in
theorem child_pair : ChildPair childBound := by
  intro base c d site off s t left right ctxL ctxR readyL readyR pc equal member allowed
  have both := equal_entry left right pc equal
  have writable := supported_writable allowed
  rcases site with ⟨i, op⟩
  have policyPart := allowed
  rw [supported, Bool.and_eq_true] at policyPart
  cases op with
  | square a =>
    have policy : a.buffer ≠ .output ∧ i.buffer ≠ .output := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using policyPart.2
    let x := square_invocation c ctxL i a left member writable policy.1 policy.2 readyL.first
    let y := square_invocation d ctxR i a right member writable policy.1 policy.2 readyR.first
    have seen : BlsFp2Square.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.1 i rfl, both.2.2.2.2.1 a rfl, both.2.2.1⟩
    have one : (anchor c.cpu x86SquareDelta).rip = (anchor d.cpu x86SquareDelta).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 x86SquareDelta) pc
    obtain ⟨eventsL, proofL, traceL⟩ := square_execution c ctxL i a left member writable policy.1 policy.2 readyL.first
    obtain ⟨eventsR, proofR, traceR⟩ := square_execution d ctxR i a right member writable policy.1 policy.2 readyR.first
    have traces := square_trace_across one x y seen traceL traceR
    exact ⟨_, _, _, le_of_eq (BlsFp2Square.X86_64.call_length traceL), proofL, traces.symm ▸ proofR⟩
  | multiply a b =>
    have policy : a.buffer ≠ .output ∧ b.buffer ≠ .output := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using policyPart.2
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    let x := nested_multiply_inputs c ctxL i a b left member writable policy.1 policy.2 caL cbL
    let y := nested_multiply_inputs d ctxR i a b right member writable policy.1 policy.2 caR cbR
    have seen : BlsFp2Mul.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.1 i rfl, both.2.2.2.2.1 a rfl,
        both.2.2.2.2.2 b rfl, both.2.2.1⟩
    have one : (anchor c.cpu x86MultiplyDelta).rip = (anchor d.cpu x86MultiplyDelta).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 x86MultiplyDelta) pc
    obtain ⟨eL, doneL, observedL⟩ := multiply_execution c ctxL i a b left member writable policy.1 policy.2 caL cbL
    obtain ⟨eR, doneR, observedR⟩ := multiply_execution d ctxR i a b right member writable policy.1 policy.2 caR cbR
    have traces := mul_trace_across one x y seen observedL observedR
    exact ⟨_, _, _, le_of_eq (BlsFp2Mul.X86_64.call_length observedL), doneL, traces.symm ▸ doneR⟩
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first pc equal

end Crypto.BlsG2Affine.X86_64
