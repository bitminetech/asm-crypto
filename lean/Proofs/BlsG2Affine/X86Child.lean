import Proofs.BlsG2Affine.X86Stages
import Proofs.BlsG2Affine.X86Multiply
import Proofs.BlsG2Affine.X86Square
import Proofs.BlsG2Affine.X86PostCall
import Proofs.BlsFp2SquareStandard.X86Trace
import Proofs.BlsFp2MulStandard.X86Trace

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

def childBound : Operation → Nat
  | .square _ => BlsFp2SquareStandard.X86_64.traceCount accelerated
  | .multiply .. => BlsFp2MulStandard.X86_64.traceCount accelerated + 75
  | .inverse _ => BlsFp2Inverse.X86_64.instructionBound accelerated

private theorem mul_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2MulStandard.X86_64.Invocation accelerated a) (t : BlsFp2MulStandard.X86_64.Invocation accelerated b)
    (same : BlsFp2MulStandard.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2MulStandard.X86_64.CallObservation accelerated s.cpu s.authority e)
    (tail : BlsFp2MulStandard.X86_64.CallObservation accelerated t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2MulStandard.X86_64.public_trace s t same head tail

private theorem square_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2SquareStandard.X86_64.Invocation accelerated a) (t : BlsFp2SquareStandard.X86_64.Invocation accelerated b)
    (same : BlsFp2SquareStandard.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2SquareStandard.X86_64.CallObservation accelerated s.cpu s.authority e)
    (tail : BlsFp2SquareStandard.X86_64.CallObservation accelerated t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2SquareStandard.X86_64.public_trace s t same head tail

private theorem equal_entry {c d s t : Cpu} {site : Site} {off : Nat}
    (a : Entered c s site off) (b : Entered d t site off)
    (pc : c.rip = d.rip) (equal : layout c = layout d) :
    s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp ∧
    s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp) ∧
    (∀ p, site.nativeArguments[0]? = some p → s.regs.get .rdi = t.regs.get .rdi) ∧
    (∀ p, site.nativeArguments[1]? = some p → s.regs.get .rsi = t.regs.get .rsi) ∧
    (∀ p, site.nativeArguments[2]? = some p → s.regs.get .rdx = t.regs.get .rdx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.pc, b.pc, pc]
  · rw [a.sp, b.sp, equal]
  · rw [a.continuation, b.continuation, pc]
  · intro p found; rw [a.arg0 p found, b.arg0 p found, equal]
  · intro p found; rw [a.arg1 p found, b.arg1 p found, equal]
  · intro p found; rw [a.arg2 p found, b.arg2 p found, equal]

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
    off + 5 = copyStart out := by
  have check : stages.all (fun datum => match datum.1.output with
    | .output i => decide (datum.2 + 5 = copyStart i)
    | _ => true) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ member)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 11500000 in
theorem child_pair : ChildPair childBound := by
  intro base c d site off s t left right ctxL ctxR readyL readyR pc equal member allowed
  have both := equal_entry left right pc equal
  have writable := supported_writable allowed
  have destWritable := site.destination_noninput writable
  have apart := stage_distinct site off member
  rcases site with ⟨i, op⟩
  have policyPart := allowed
  rw [supported, Bool.and_eq_true] at policyPart
  cases op with
  | square a =>
    have policy : a.buffer ≠ .output ∧ i.buffer ≠ .output := by
      simpa [Operation.firstInput, Operation.secondInput] using policyPart.2
    have input := policy.1
    have out := policy.2
    have dst : (⟨i, .square a⟩ : Site).destination = i := by
      cases i <;> simp_all [Site.destination, Operand.buffer]
    have bytes : afterBytes ⟨i, .square a⟩ = 0 := by
      cases i <;> simp_all [afterBytes, afterCall, Operand.buffer]
    have readDst : (⟨i, .square a⟩ : Site).destination.buffer ≠ .output := dst.symm ▸ out
    let x := BlsFp2SquareStandard.X86_64.clipped (square_resources c ctxL i a left member destWritable readDst input apart.1 readyL.first)
    let y := BlsFp2SquareStandard.X86_64.clipped (square_resources d ctxR i a right member destWritable readDst input apart.1 readyR.first)
    have seen : BlsFp2SquareStandard.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.2.1 _ rfl, both.2.2.2.1 _ rfl, both.2.2.1⟩
    have one := congrArg (fun p => p + BitVec.ofInt 64 x86SquareDelta) pc
    obtain ⟨e, proofL, traceL⟩ := square_execution c ctxL i a left member destWritable readDst input apart.1 readyL.first
    obtain ⟨f, proofR, traceR⟩ := square_execution d ctxR i a right member destWritable readDst input apart.1 readyR.first
    have traces := square_trace_across one x y seen traceL traceR
    exact ⟨_, _, e, le_of_eq (BlsFp2SquareStandard.X86_64.call_length traceL),
      proofL.direct dst bytes, traces.symm ▸ proofR.direct dst bytes⟩
  | multiply a b =>
    have policy : a.buffer ≠ .output ∧ b.buffer ≠ .output := by
      simpa [supported, Operation.firstInput, Operation.secondInput] using policyPart.2
    have caL := readyL.first
    have cbL := readyL.second b rfl
    have caR := readyR.first
    have cbR := readyR.second b rfl
    let x := BlsFp2MulStandard.X86_64.clipped (multiply_resources c ctxL i a b left member destWritable policy.1 apart.1 caL policy.2 (apart.2 b rfl) cbL)
    let y := BlsFp2MulStandard.X86_64.clipped (multiply_resources d ctxR i a b right member destWritable policy.1 apart.1 caR policy.2 (apart.2 b rfl) cbR)
    have seen : BlsFp2MulStandard.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.2.2 _ rfl,
        both.2.2.2.2.1 _ rfl, both.2.2.2.1 _ rfl, both.2.2.1⟩
    have one := congrArg (fun p => p + BitVec.ofInt 64 x86MultiplyDelta) pc
    obtain ⟨eL, doneL, observedL⟩ := multiply_execution c ctxL i a b left member destWritable policy.1 apart.1 caL policy.2 (apart.2 b rfl) cbL
    obtain ⟨eR, doneR, observedR⟩ := multiply_execution d ctxR i a b right member destWritable policy.1 apart.1 caR policy.2 (apart.2 b rfl) cbR
    have traces := mul_trace_across one x y seen observedL observedR
    have length := BlsFp2MulStandard.X86_64.call_length observedL
    cases i with
    | input j => exact False.elim (writable rfl)
    | temporary j =>
      exact ⟨_, _, eL, by change _ ≤ _ + 75; omega, doneL.direct rfl rfl, traces.symm ▸ doneR.direct rfl rfl⟩
    | output j =>
      have offEq := copy_start j _ _ member
      have slotL := doneL.returns.trans left.continuation
      have slotR := doneR.returns.trans right.continuation
      simp only [resume, offEq] at slotL slotR
      have workL := doneL.stack
      have workR := doneR.stack
      rw [left.sp, BitVec.sub_add_cancel] at workL
      rw [right.sp, BitVec.sub_add_cancel] at workR
      have outL := (doneL.kept 0).trans left.output
      have outR := (doneR.kept 0).trans right.output
      let u := BlsFp2MulStandard.X86_64.complete accelerated s
      let v := BlsFp2MulStandard.X86_64.complete accelerated t
      have continuedL := copied c u j slotL doneL.live doneL.context workL outL
      have continuedR := copied d v j slotR doneR.live doneR.context workR outR
      have samePC : u.rip = v.rip := by rw [slotL, slotR, pc]
      have safe : canonical (Crypto.ChaCha20.X86_64.execute (copySetup j) u).rip = true := by
        rw [(setup_effect u j doneL.live).pc, slotL, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact ((c.codeRights .wrapper).code (copyHead j) (copy_head_bound j)).1
      have sameTrace := copy_public j samePC doneL.live doneR.live workL (equal ▸ workR) outL
        (equal ▸ outR) (valid_layout c) safe
      refine ⟨copyDone u j, copyDone v j, eL ++ copyEvents u j, ?_, append_copy j doneL continuedL, ?_⟩
      · rw [List.length_append, length, copy_length]
        rfl
      · rw [traces, sameTrace]
        exact append_copy j doneR continuedR
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first pc equal

end Crypto.BlsG2Affine.X86_64
