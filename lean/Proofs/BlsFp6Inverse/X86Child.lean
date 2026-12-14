import Proofs.BlsFp6Inverse.X86Stages
import Proofs.BlsFp6Inverse.X86Add
import Proofs.BlsFp6Inverse.X86Sub
import Proofs.BlsFp6Inverse.X86Nonresidue
import Proofs.BlsFp6Inverse.X86Multiply
import Proofs.BlsFp6Inverse.X86Square
import Proofs.BlsFp2SquareStandard.X86Equal
import Proofs.BlsFp2MulStandard.X86Equal

namespace Crypto.BlsFp6Inverse.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

def childBound : Operation → Nat
  | .square _ => BlsFp2SquareStandard.X86_64.traceCount hasADX
  | .multiply .. => BlsFp2MulStandard.X86_64.traceCount hasADX
  | .add .. => BlsFp2AddStandard.X86_64.stepCount
  | .subtract .. => BlsFp2SubStandard.X86_64.stepCount
  | .nonresidue _ => BlsFp2MulNrStandard.X86_64.stepCount
  | .inverse _ => BlsFp2Inverse.X86_64.instructionBound hasADX

private theorem mul_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2MulStandard.X86_64.Invocation hasADX a) (t : BlsFp2MulStandard.X86_64.Invocation hasADX b)
    (same : BlsFp2MulStandard.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2MulStandard.X86_64.CallObservation hasADX s.cpu s.authority e)
    (tail : BlsFp2MulStandard.X86_64.CallObservation hasADX t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2MulStandard.X86_64.public_trace s t same head tail

private theorem square_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2SquareStandard.X86_64.Invocation hasADX a) (t : BlsFp2SquareStandard.X86_64.Invocation hasADX b)
    (same : BlsFp2SquareStandard.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2SquareStandard.X86_64.CallObservation hasADX s.cpu s.authority e)
    (tail : BlsFp2SquareStandard.X86_64.CallObservation hasADX t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2SquareStandard.X86_64.public_trace s t same head tail

private theorem add_paired {a b : Val} (one : a = b)
    {x : BlsFp2AddStandard.X86_64.Call hasADX a} {y : BlsFp2AddStandard.X86_64.Call hasADX b}
    {h l m u t h' l' m' u' t' : List Event}
    (p : BlsFp2AddStandard.X86_64.Run x h l m u t) (q : BlsFp2AddStandard.X86_64.Run y h' l' m' u' t')
    (same : BlsFp2AddStandard.X86_64.SamePublic x.cpu y.cpu) :
    BlsFp2AddStandard.X86_64.events x h l m u t = BlsFp2AddStandard.X86_64.events y h' l' m' u' t' := by
  cases one
  exact BlsFp2AddStandard.X86_64.paired p q same

private theorem sub_paired {a b : Val} (one : a = b)
    {x : BlsFp2SubStandard.X86_64.Call hasADX a} {y : BlsFp2SubStandard.X86_64.Call hasADX b}
    {h l m u t h' l' m' u' t' : List Event}
    (p : BlsFp2SubStandard.X86_64.Run x h l m u t) (q : BlsFp2SubStandard.X86_64.Run y h' l' m' u' t')
    (same : BlsFp2SubStandard.X86_64.SamePublic x.cpu y.cpu) :
    BlsFp2SubStandard.X86_64.events x h l m u t = BlsFp2SubStandard.X86_64.events y h' l' m' u' t' := by
  cases one
  exact BlsFp2SubStandard.X86_64.paired p q same

private theorem mulnr_paired {a b : Val} (one : a = b)
    {x : BlsFp2MulNrStandard.X86_64.Call hasADX a} {y : BlsFp2MulNrStandard.X86_64.Call hasADX b}
    {h l m u t h' l' m' u' t' : List Event}
    (p : BlsFp2MulNrStandard.X86_64.Run x h l m u t) (q : BlsFp2MulNrStandard.X86_64.Run y h' l' m' u' t')
    (same : BlsFp2MulNrStandard.X86_64.SamePublic x.cpu y.cpu) :
    BlsFp2MulNrStandard.X86_64.events x h l m u t = BlsFp2MulNrStandard.X86_64.events y h' l' m' u' t' := by
  cases one
  exact BlsFp2MulNrStandard.X86_64.paired p q same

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
    have fresh : Operand.work i ≠ a := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    have one : (anchor c.cpu (if hasADX then x86ShaSquareDelta else x86SquareDelta)).rip = (anchor d.cpu (if hasADX then x86ShaSquareDelta else x86SquareDelta)).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 (if hasADX then x86ShaSquareDelta else x86SquareDelta)) pc
    let x := BlsFp2SquareStandard.X86_64.clipped (square_resources c ctxL i a left member fresh readyL.first)
    let y := BlsFp2SquareStandard.X86_64.clipped (square_resources d ctxR i a right member fresh readyR.first)
    have seen : BlsFp2SquareStandard.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.2.1 (.work i) rfl, both.2.2.2.1 a rfl, both.2.2.1⟩
    obtain ⟨e, doneL, obsL⟩ := square_execution c ctxL i a left member fresh readyL.first
    obtain ⟨f, doneR, obsR⟩ := square_execution d ctxR i a right member fresh readyR.first
    have same : e = f := square_trace_across one x y seen obsL obsR
    exact ⟨_, _, e, (BlsFp2SquareStandard.X86_64.call_length obsL).le, doneL, same.symm ▸ doneR⟩
  | multiply a b =>
    have fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    have one : (anchor c.cpu (if hasADX then x86ShaMulDelta else x86MulDelta)).rip = (anchor d.cpu (if hasADX then x86ShaMulDelta else x86MulDelta)).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 (if hasADX then x86ShaMulDelta else x86MulDelta)) pc
    let x := BlsFp2MulStandard.X86_64.clipped (multiply_resources c ctxL i a b left member fresh readyL.first (readyL.second b rfl))
    let y := BlsFp2MulStandard.X86_64.clipped (multiply_resources d ctxR i a b right member fresh readyR.first (readyR.second b rfl))
    have seen : BlsFp2MulStandard.X86_64.SamePublic x.cpu y.cpu :=
      ⟨both.1, both.2.1, both.2.2.2.2.2 (.work i) rfl, both.2.2.2.2.1 b rfl, both.2.2.2.1 a rfl, both.2.2.1⟩
    obtain ⟨e, doneL, obsL⟩ := multiply_execution c ctxL i a b left member fresh readyL.first (readyL.second b rfl)
    obtain ⟨f, doneR, obsR⟩ := multiply_execution d ctxR i a b right member fresh readyR.first (readyR.second b rfl)
    have same : e = f := mul_trace_across one x y seen obsL obsR
    exact ⟨_, _, e, (BlsFp2MulStandard.X86_64.call_length obsL).le, doneL, same.symm ▸ doneR⟩
  | add a b =>
    have fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    have one : (anchor c.cpu (if hasADX then x86ShaAddDelta else x86AddDelta)).rip = (anchor d.cpu (if hasADX then x86ShaAddDelta else x86AddDelta)).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 (if hasADX then x86ShaAddDelta else x86AddDelta)) pc
    obtain ⟨h, l, j, u, k, obsL, doneL⟩ := Add.execute c ctxL i a b left member fresh readyL.first (readyL.second b rfl)
    obtain ⟨h', l', j', u', k', obsR, doneR⟩ := Add.execute d ctxR i a b right member fresh readyR.first (readyR.second b rfl)
    have same := add_paired one obsL obsR
      ⟨both.2.1, both.2.2.2.1 a rfl, both.2.2.2.2.1 b rfl, both.2.2.2.2.2 (.work i) rfl, both.2.2.1⟩
    exact ⟨_, _, _, obsL.event_count.le, doneL, same.symm ▸ doneR⟩
  | subtract a b =>
    have fresh : Operand.work i ≠ a ∧ Operand.work i ≠ b := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    have one : (anchor c.cpu (if hasADX then x86ShaSubDelta else x86SubDelta)).rip = (anchor d.cpu (if hasADX then x86ShaSubDelta else x86SubDelta)).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 (if hasADX then x86ShaSubDelta else x86SubDelta)) pc
    obtain ⟨h, l, j, u, k, obsL, doneL⟩ := Sub.execute c ctxL i a b left member fresh readyL.first (readyL.second b rfl)
    obtain ⟨h', l', j', u', k', obsR, doneR⟩ := Sub.execute d ctxR i a b right member fresh readyR.first (readyR.second b rfl)
    have same := sub_paired one obsL obsR
      ⟨both.2.1, both.2.2.2.1 a rfl, both.2.2.2.2.1 b rfl, both.2.2.2.2.2 (.work i) rfl, both.2.2.1⟩
    exact ⟨_, _, _, obsL.event_count.le, doneL, same.symm ▸ doneR⟩
  | nonresidue a =>
    have fresh : Operand.work i ≠ a := by
      simpa [supported, Site.disjoint, Operation.firstInput, Operation.secondInput, ne_comm] using allowed
    have one : (anchor c.cpu (if hasADX then x86ShaNonresidueDelta else x86NonresidueDelta)).rip = (anchor d.cpu (if hasADX then x86ShaNonresidueDelta else x86NonresidueDelta)).rip :=
      congrArg (fun p => p + BitVec.ofInt 64 (if hasADX then x86ShaNonresidueDelta else x86NonresidueDelta)) pc
    obtain ⟨h, l, j, u, k, obsL, doneL⟩ := Nonresidue.execute c ctxL i a left member fresh readyL.first
    obtain ⟨h', l', j', u', k', obsR, doneR⟩ := Nonresidue.execute d ctxR i a right member fresh readyR.first
    have same := mulnr_paired one obsL obsR
      ⟨both.2.1, both.2.2.2.1 a rfl, both.2.2.2.2.1 (.work i) rfl, both.2.2.1⟩
    exact ⟨_, _, _, obsL.event_count.le, doneL, same.symm ▸ doneR⟩
  | inverse a =>
    have policy : (⟨i, .inverse a⟩ : Site) = inverseSite := by
      have h := allowed
      simp only [supported, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    cases policy
    exact inverse_pair c d left right ctxL ctxR member readyL.first readyR.first pc equal

end Crypto.BlsFp6Inverse.X86_64
