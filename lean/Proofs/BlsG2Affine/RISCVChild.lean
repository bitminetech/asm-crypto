import Proofs.BlsG2Affine.RISCVCopyReplay
import Proofs.BlsG2Affine.RISCVStages
import Proofs.BlsFp2SquareStandard.RISCVTrace
import Proofs.BlsFp2MulStandard.RISCVTrace

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.AES128CTR.RISCV64 (observations_length)

def childBound : Operation → Nat
  | .square _ => BlsFp2SquareStandard.RISCV64.traceCount
  | .multiply .. => BlsFp2MulStandard.RISCV64.traceCount + 75
  | .inverse _ => BlsFp2Inverse.RISCV64.instructionBound

private theorem mul_trace_across {a b : Addr} (one : a = b)
    (s : BlsFp2MulStandard.RISCV64.Invocation a) (t : BlsFp2MulStandard.RISCV64.Invocation b)
    (same : BlsFp2MulStandard.RISCV64.SamePublic s.cpu t.cpu) :
    BlsFp2MulStandard.RISCV64.trace s.cpu = BlsFp2MulStandard.RISCV64.trace t.cpu := by
  cases one
  exact BlsFp2MulStandard.RISCV64.public_trace s t same

private theorem equal_entry {c d s t : CPU} {site : Site} {off : Nat}
    (a : Entered c s site off) (b : Entered d t site off)
    (pc : c.pc = d.pc) (equal : layout c = layout d) :
    s.pc = t.pc ∧ s.reg 2#5 = t.reg 2#5 ∧ s.reg 1#5 = t.reg 1#5 ∧
    (∀ p, site.nativeArguments[0]? = some p → s.reg 10#5 = t.reg 10#5) ∧
    (∀ p, site.nativeArguments[1]? = some p → s.reg 11#5 = t.reg 11#5) ∧
    (∀ p, site.nativeArguments[2]? = some p → s.reg 12#5 = t.reg 12#5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.pc, b.pc, anchor, anchor, pc]
  · rw [a.pointers.work, b.pointers.work, equal]
  · rw [a.link, b.link, pc]
  · intro p found; rw [a.argument0 p found, b.argument0 p found, equal]
  · intro p found; rw [a.argument1 p found, b.argument1 p found, equal]
  · intro p found; rw [a.argument2 p found, b.argument2 p found, equal]

private theorem stage_distinct (site : Site) (off : Nat) (member : (site, off) ∈ stages) :
    site.destination ≠ site.operation.firstInput ∧
      ∀ b, site.operation.secondInput = some b → site.destination ≠ b := by
  have checked : stages.all (fun datum => decide (datum.1.destination ≠ datum.1.operation.firstInput) &&
    datum.1.operation.secondInput.all (fun b => decide (datum.1.destination ≠ b))) = true := by decide +kernel
  have actual := List.all_eq_true.mp checked (site, off) member
  rw [Bool.and_eq_true] at actual
  exact ⟨of_decide_eq_true actual.1, fun b hit => by simpa only [hit, Option.all_some, decide_eq_true_eq] using actual.2⟩

private theorem copy_start (out : Fin 2) (op : Operation) (off : Nat)
    (member : ((⟨.output out, op⟩ : Site), off) ∈ stages) :
    off + 4 = copyStart out := by
  have check : stages.all (fun datum => match datum.1.output with
    | .output i => decide (datum.2 + 4 = copyStart i)
    | _ => true) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ member)

private theorem square_trace_across {a b : Addr} (one : a = b)
    (s : BlsFp2SquareStandard.RISCV64.Invocation a) (t : BlsFp2SquareStandard.RISCV64.Invocation b)
    (same : BlsFp2SquareStandard.RISCV64.SamePublic s.cpu t.cpu) :
    BlsFp2SquareStandard.RISCV64.trace s.cpu = BlsFp2SquareStandard.RISCV64.trace t.cpu := by
  cases one
  exact BlsFp2SquareStandard.RISCV64.public_trace s t same

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11500000 in
theorem child_pair : ChildPair childBound := by
  intro base c d site off s t left right ctxL ctxR readyL readyR pc equal member allowed even
  have both := equal_entry left right pc equal
  have writable := supported_writable allowed
  have destWritable := site.destination_noninput writable
  have apart := stage_distinct site off member
  rcases site with ⟨i, op⟩
  have policyPart := allowed
  rw [supported, Bool.and_eq_true] at policyPart
  cases op with
  | square a =>
    have input : a.buffer ≠ .output := by simpa [supported, Operation.firstInput, Operation.secondInput] using policyPart.2
    have out : i.buffer ≠ .output := by
      have checked : stages.all (fun datum => match datum.1.operation with
        | .square _ => decide (datum.1.output.buffer ≠ .output)
        | _ => true) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp checked _ member)
    have dst : (⟨i, .square a⟩ : Site).destination = i := by
      cases i <;> simp_all [Site.destination, Operand.buffer]
    have bytes : afterBytes ⟨i, .square a⟩ = 0 := by
      cases i <;> simp_all [afterBytes, afterCall, Operand.buffer]
    let x := BlsFp2SquareStandard.RISCV64.clipped (square_resources c ctxL i a left even destWritable input apart.1 readyL.first)
    let y := BlsFp2SquareStandard.RISCV64.clipped (square_resources d ctxR i a right even destWritable input apart.1 readyR.first)
    have seen : BlsFp2SquareStandard.RISCV64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.2.1 _ rfl, both.2.2.2.1 _ rfl, both.2.2.1⟩
    have one := congrArg (fun p => p + BitVec.ofInt 64 riscvSquareDelta) pc
    have traces := square_trace_across one x y seen
    obtain ⟨u, proofL⟩ := square_execution c ctxL i a left even destWritable input apart.1 readyL.first
    obtain ⟨v, proofR⟩ := square_execution d ctxR i a right even destWritable input apart.1 readyR.first
    exact ⟨u, v, _, le_of_eq (BlsFp2SquareStandard.RISCV64.trace_count _),
      proofL.direct dst bytes, traces.symm ▸ proofR.direct dst bytes⟩
  | multiply a b =>
    have policy : a.buffer ≠ .output ∧ b.buffer ≠ .output := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using policyPart.2
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    let x := BlsFp2MulStandard.RISCV64.clipped (multiply_resources c ctxL i a b left even destWritable policy.1 apart.1 caL policy.2 (apart.2 b rfl) cbL)
    let y := BlsFp2MulStandard.RISCV64.clipped (multiply_resources d ctxR i a b right even destWritable policy.1 apart.1 caR policy.2 (apart.2 b rfl) cbR)
    have seen : BlsFp2MulStandard.RISCV64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.2.2 _ rfl, both.2.2.2.1 _ rfl,
        both.2.2.2.2.1 _ rfl, both.2.2.1⟩
    have one := congrArg (fun p => p + BitVec.ofInt 64 riscvMultiplyDelta) pc
    have traces := mul_trace_across one x y seen
    obtain ⟨u, doneL⟩ := multiply_execution c ctxL i a b left even destWritable policy.1 apart.1 caL policy.2 (apart.2 b rfl) cbL
    obtain ⟨v, doneR⟩ := multiply_execution d ctxR i a b right even destWritable policy.1 apart.1 caR policy.2 (apart.2 b rfl) cbR
    let events := BlsFp2MulStandard.RISCV64.trace x.cpu
    have length := BlsFp2MulStandard.RISCV64.trace_count x.cpu
    cases i with
    | input j => exact False.elim (writable rfl)
    | temporary j =>
      exact ⟨_, _, events, by change events.length ≤ _ + 75; rw [show events.length = _ from length]; omega, doneL.direct rfl rfl, traces.symm ▸ doneR.direct rfl rfl⟩
    | output j =>
      have offEq := copy_start j _ _ member
      have startL := doneL.returns.trans left.link
      have startR := doneR.returns.trans right.link
      rw [offEq] at startL startR
      have spL := doneL.stack.trans left.pointers.work
      have spR := doneR.stack.trans right.pointers.work
      have dstL := (doneL.kept 9 (by decide)).trans left.pointers.output
      have dstR := (doneR.kept 9 (by decide)).trans right.pointers.output
      have samePC : u.pc = v.pc := by rw [startL,startR,pc]
      have traceCopy := copy_public c d j samePC equal spL spR dstL dstR
      refine ⟨copyDone u j, copyDone v j, events ++ copyEvents u j, ?_, append_copy j doneL startL spL dstL, ?_⟩
      · rw [List.length_append, length, copy_length]
        rfl
      · change ChildResult d t (copyDone v j) ⟨.output j, .multiply a b⟩ (BlsFp2MulStandard.RISCV64.trace x.cpu ++ copyEvents u j)
        rw [traces, traceCopy]
        exact append_copy j doneR startR spR dstR
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR even readyL.first readyR.first pc equal

end Crypto.BlsG2Affine.RISCV64
