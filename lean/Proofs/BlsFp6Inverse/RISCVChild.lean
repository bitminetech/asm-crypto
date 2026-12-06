import Proofs.BlsFp6Inverse.RISCVStages
import Proofs.BlsFp6Inverse.RISCVAdd
import Proofs.BlsFp6Inverse.RISCVSub
import Proofs.BlsFp6Inverse.RISCVNonresidue
import Proofs.BlsFp6Inverse.RISCVMulChild
import Proofs.BlsFp2Square.RISCVEqual

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.AES128CTR.RISCV64 (observations_length)

def childBound : Operation → Nat
  | .square _ => BlsFp2Square.RISCV64.traceCount
  | .multiply .. => BlsFp2Mul.RISCV64.traceCount
  | .add .. => 300
  | .subtract .. => 300
  | .nonresidue _ => 303
  | .inverse _ => BlsFp2Inverse.RISCV64.instructionBound

private theorem add_count (s : CPU) : (BlsFp2Add.RISCV64.observation s).length ≤ 300 := by
  simp only [BlsFp2Add.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem sub_count (s : CPU) : (BlsFp2Sub.RISCV64.observation s).length ≤ 300 := by
  simp only [BlsFp2Sub.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem nr_count (s : CPU) : (BlsFp2MulNr.RISCV64.observation s).length ≤ 303 := by
  have loops (s : CPU) (n : Nat) : (BlsFp2MulNr.RISCV64.loopObservations s n).length = 6 * n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      simp only [BlsFp2MulNr.RISCV64.loopObservations, List.length_append, observations_length, ih, Nat.mul_succ]
      rfl
  simp only [BlsFp2MulNr.RISCV64.observation, loops, List.length_append, observations_length]
  decide +kernel

private theorem mul_trace_across {a b : Addr} (one : a = b)
    (s : BlsFp2Mul.RISCV64.Invocation a) (t : BlsFp2Mul.RISCV64.Invocation b)
    (same : BlsFp2Mul.RISCV64.SamePublic s.cpu t.cpu) :
    BlsFp2Mul.RISCV64.trace s.cpu = BlsFp2Mul.RISCV64.trace t.cpu := by
  cases one
  exact BlsFp2Mul.RISCV64.public_trace s t same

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
    have source : a.group ≠ .result := by simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    obtain ⟨x, y, doneL, doneR⟩ := square_pair c d i a left right ctxL ctxR even source
      readyL.first readyR.first pc equal
    exact ⟨x, y, _, le_of_eq (BlsFp2Square.RISCV64.trace_count _), doneL, doneR⟩
  | multiply a b =>
    have policy : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    let x := nested_multiply_inputs c ctxL i a b left even policy.1 policy.2 caL cbL
    let y := nested_multiply_inputs d ctxR i a b right even policy.1 policy.2 caR cbR
    have seen : BlsFp2Mul.RISCV64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl,
        both.2.2.2.2.2 b rfl, both.2.2.1⟩
    have one : (anchor c.cpu riscvMulDelta).pc = (anchor d.cpu riscvMulDelta).pc :=
      congrArg (fun p => p + BitVec.ofInt 64 riscvMulDelta) pc
    have traces := mul_trace_across one x y seen
    obtain ⟨outL, doneL⟩ := multiply_execution c ctxL i a b left even policy.1 policy.2 caL cbL
    obtain ⟨outR, doneR⟩ := multiply_execution d ctxR i a b right even policy.1 policy.2 caR cbR
    rw [show BlsFp2Mul.RISCV64.trace (view (BlsFp2Mul.RISCV64.parameters t) t) =
      BlsFp2Mul.RISCV64.trace (view (BlsFp2Mul.RISCV64.parameters s) s) from traces.symm] at doneR
    exact ⟨outL, outR, _, le_of_eq (BlsFp2Mul.RISCV64.trace_count _), doneL, doneR⟩
  | add a b =>
    have policy : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    have boundL := (Add.inputs c ctxL i a b left even policy.1 policy.2 caL cbL).1
    have boundR := (Add.inputs d ctxR i a b right even policy.1 policy.2 caR cbR).1
    have traces := BlsFp2Add.RISCV64.public_trace boundL boundR ⟨both.1, both.2.1, both.2.2.1,
        both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl, both.2.2.2.2.2 b rfl⟩
    obtain ⟨outL, doneL⟩ := Add.execute c ctxL i a b left even policy.1 policy.2 caL cbL
    obtain ⟨outR, doneR⟩ := Add.execute d ctxR i a b right even policy.1 policy.2 caR cbR
    exact ⟨outL, outR, _, add_count _, doneL, traces.symm ▸ doneR⟩
  | subtract a b =>
    have policy : a.group ≠ .result ∧ b.group ≠ .result := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    have boundL := (Sub.inputs c ctxL i a b left even policy.1 policy.2 caL cbL).1
    have boundR := (Sub.inputs d ctxR i a b right even policy.1 policy.2 caR cbR).1
    have traces := BlsFp2Sub.RISCV64.public_trace boundL boundR ⟨both.1, both.2.1, both.2.2.1,
        both.2.2.2.1 (.work i) rfl, both.2.2.2.2.1 a rfl, both.2.2.2.2.2 b rfl⟩
    obtain ⟨outL, doneL⟩ := Sub.execute c ctxL i a b left even policy.1 policy.2 caL cbL
    obtain ⟨outR, doneR⟩ := Sub.execute d ctxR i a b right even policy.1 policy.2 caR cbR
    exact ⟨outL, outR, _, sub_count _, doneL, traces.symm ▸ doneR⟩
  | nonresidue a =>
    have source : a.group ≠ .result := by simpa [supported, Operation.firstInput, Operation.secondInput] using allowed
    have boundL := (Nonresidue.inputs c ctxL i a left even source readyL.first).1
    have boundR := (Nonresidue.inputs d ctxR i a right even source readyR.first).1
    have traces := BlsFp2MulNr.RISCV64.public_trace boundL boundR
      ⟨both.1, both.2.1, both.2.2.2.2.1 a rfl, both.2.2.2.1 (.work i) rfl, both.2.2.1⟩
    obtain ⟨outL, doneL⟩ := Nonresidue.execute c ctxL i a left even source readyL.first
    obtain ⟨outR, doneR⟩ := Nonresidue.execute d ctxR i a right even source readyR.first
    exact ⟨outL, outR, _, nr_count _, doneL, traces.symm ▸ doneR⟩
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR even readyL.first readyR.first pc equal

end Crypto.BlsFp6Inverse.RISCV64
