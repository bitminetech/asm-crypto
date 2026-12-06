import Proofs.BlsFp6Inverse.X86Stages
import Proofs.BlsFp6Inverse.X86Add
import Proofs.BlsFp6Inverse.X86Sub
import Proofs.BlsFp6Inverse.X86Nonresidue
import Proofs.BlsFp6Inverse.X86Multiply
import Proofs.BlsFp6Inverse.X86Square
import Proofs.BlsFp2Square.X86Equal
import Proofs.BlsFp2Mul.X86Equal

namespace Crypto.BlsFp6Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

def childBound : Operation → Nat
  | .square _ => BlsFp2Square.X86_64.traceCount
  | .multiply .. => BlsFp2Mul.X86_64.traceCount
  | .add .. => 104
  | .subtract .. => 122
  | .nonresidue _ => 138
  | .inverse _ => BlsFp2Inverse.X86_64.instructionBound

private theorem nr_count {s : Cpu} {a : Authority} {trace : BlsFp2MulNr.X86_64.Trace}
    (r : BlsFp2MulNr.X86_64.Route s a trace) : trace.events.length = 138 := by
  simp only [BlsFp2MulNr.X86_64.Trace.events, List.length_append, List.length_singleton,
    r.prologue.event_count, r.subtract.event_count, r.args.event_count, r.addition.event_count, r.setup.event_count,
    r.copied.event_count, r.epilogue.event_count]
  decide +kernel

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
  rcases site with ⟨i, op⟩
  cases op with
  | square a =>
    have policy : a.group ≠ .result ∧ (Operand.work i).group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    let x := square_invocation c ctxL i a left member policy.1 policy.2 readyL.first
    let y := square_invocation d ctxR i a right member policy.1 policy.2 readyR.first
    have seen : BlsFp2Square.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl, both.2.2.1⟩
    have one : (anchor c.cpu x86SquareDelta).rip = (anchor d.cpu x86SquareDelta).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 x86SquareDelta) pc
    obtain ⟨eventsL, proofL, traceL⟩ := square_execution c ctxL i a left member policy.1 policy.2 readyL.first
    obtain ⟨eventsR, proofR, traceR⟩ := square_execution d ctxR i a right member policy.1 policy.2 readyR.first
    have traces := square_trace_across one x y seen traceL traceR
    exact ⟨_, _, _, le_of_eq (BlsFp2Square.X86_64.call_length traceL), proofL, traces.symm ▸ proofR⟩
  | multiply a b =>
    have policy : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    let x := nested_multiply_inputs c ctxL i a b left member policy.1 policy.2 caL cbL
    let y := nested_multiply_inputs d ctxR i a b right member policy.1 policy.2 caR cbR
    have seen : BlsFp2Mul.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl,
        both.2.2.2.2.2 b rfl, both.2.2.1⟩
    have one : (anchor c.cpu x86MulDelta).rip = (anchor d.cpu x86MulDelta).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 x86MulDelta) pc
    obtain ⟨eL, doneL, observedL⟩ := multiply_execution c ctxL i a b left member policy.1 policy.2 caL cbL
    obtain ⟨eR, doneR, observedR⟩ := multiply_execution d ctxR i a b right member policy.1 policy.2 caR cbR
    have traces := mul_trace_across one x y seen observedL observedR
    exact ⟨_, _, _, le_of_eq (BlsFp2Mul.X86_64.call_length observedL), doneL, traces.symm ▸ doneR⟩
  | add a b =>
    have policy : (a.group ≠ .result ∧ b.group ≠ .result) ∧ (Operand.work i).group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    have boundL := (Add.inputs c ctxL i a b left member policy.1.1 policy.1.2 policy.2 caL cbL).1
    have boundR := (Add.inputs d ctxR i a b right member policy.1.1 policy.1.2 policy.2 caR cbR).1
    obtain ⟨traceL, routeL, doneL⟩ := Add.execute c ctxL i a b left member policy.1.1 policy.1.2 policy.2 caL cbL
    obtain ⟨traceR, routeR, doneR⟩ := Add.execute d ctxR i a b right member policy.1.1 policy.1.2 policy.2 caR cbR
    have traces := BlsFp2Add.X86_64.public_trace routeL routeR boundL boundR ⟨both.1, both.2.1,
      both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl, both.2.2.2.2.2 b rfl, both.2.2.1⟩
    exact ⟨_, _, _, le_of_eq routeL.count, doneL, traces.symm ▸ doneR⟩
  | subtract a b =>
    have policy : (a.group ≠ .result ∧ b.group ≠ .result) ∧ (Operand.work i).group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    have boundL := (Sub.inputs c ctxL i a b left member policy.1.1 policy.1.2 policy.2 caL cbL).1
    have boundR := (Sub.inputs d ctxR i a b right member policy.1.1 policy.1.2 policy.2 caR cbR).1
    obtain ⟨traceL, routeL, doneL⟩ := Sub.execute c ctxL i a b left member policy.1.1 policy.1.2 policy.2 caL cbL
    obtain ⟨traceR, routeR, doneR⟩ := Sub.execute d ctxR i a b right member policy.1.1 policy.1.2 policy.2 caR cbR
    have traces := BlsFp2Sub.X86_64.public_trace routeL routeR boundL boundR ⟨both.1, both.2.1,
      both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl, both.2.2.2.2.2 b rfl, both.2.2.1⟩
    exact ⟨_, _, _, le_of_eq routeL.count, doneL, traces.symm ▸ doneR⟩
  | nonresidue a =>
    have policy : a.group ≠ .result ∧ (Operand.work i).group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have boundL := (NR.inputs c ctxL i a left member policy.1 policy.2 readyL.first).1
    have boundR := (NR.inputs d ctxR i a right member policy.1 policy.2 readyR.first).1
    obtain ⟨traceL, routeL, doneL⟩ := NR.execute c ctxL i a left member policy.1 policy.2 readyL.first
    obtain ⟨traceR, routeR, doneR⟩ := NR.execute d ctxR i a right member policy.1 policy.2 readyR.first
    have traces := BlsFp2MulNr.X86_64.public_trace routeL routeR boundL boundR ⟨both.1, both.2.1,
      both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl, both.2.2.1⟩
    exact ⟨_, _, _, le_of_eq (nr_count routeL), doneL, traces.symm ▸ doneR⟩
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first pc equal

end Crypto.BlsFp6Inverse.X86_64
