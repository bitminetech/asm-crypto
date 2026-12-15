import Proofs.BlsSwuG.X86Stages
import Proofs.BlsSwuG.X86Add
import Proofs.BlsSwuG.X86Multiply
import Proofs.BlsFp2MulStandard.X86Equal

namespace Crypto.BlsSwuG.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

def childBound : Operation → Nat
  | .multiply .. => BlsFp2MulStandard.X86_64.traceCount hasADX
  | .add .. => BlsFp2AddStandard.X86_64.stepCount

private theorem mul_trace_across {a b : Val} (one : a = b)
    (s : BlsFp2MulStandard.X86_64.Invocation hasADX a) (t : BlsFp2MulStandard.X86_64.Invocation hasADX b)
    (same : BlsFp2MulStandard.X86_64.SamePublic s.cpu t.cpu) {e f : List Event}
    (head : BlsFp2MulStandard.X86_64.CallObservation hasADX s.cpu s.authority e)
    (tail : BlsFp2MulStandard.X86_64.CallObservation hasADX t.cpu t.authority f) : e = f := by
  cases one
  exact BlsFp2MulStandard.X86_64.public_trace s t same head tail

private theorem add_paired {a b : Val} (one : a = b)
    {x : BlsFp2AddStandard.X86_64.Call hasADX a} {y : BlsFp2AddStandard.X86_64.Call hasADX b}
    {h l m u t h' l' m' u' t' : List Event}
    (p : BlsFp2AddStandard.X86_64.Run x h l m u t) (q : BlsFp2AddStandard.X86_64.Run y h' l' m' u' t')
    (same : BlsFp2AddStandard.X86_64.SamePublic x.cpu y.cpu) :
    BlsFp2AddStandard.X86_64.events x h l m u t = BlsFp2AddStandard.X86_64.events y h' l' m' u' t' := by
  cases one
  exact BlsFp2AddStandard.X86_64.paired p q same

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

end Crypto.BlsSwuG.X86_64
