import Proofs.BlsFp2Sqrt.X86InverseChild
import Proofs.BlsFpInverse.X86StandardPaired

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (toFp fromFp)

private theorem slot_public {base : Val} {c d : Invocation base} (same : SamePublic c d) (i : Fin 4) :
    slot c.cpu i = slot d.cpu i := by
  unfold slot frame
  rw [same.stack]

structure InverseResult {base : Val} (c : Invocation base) (entry out : Cpu) : Prop where
  value : (readLimbs out.mem (slot c.cpu 0).base).value =
    fromFp ((toFp (readLimbs entry.mem (slot c.cpu 1).base).value).inverse)
  returns : out.rip = resume 10 base
  stack : out.regs.get .rsp = (workArea c.cpu).base
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  outside : ∀ p, ¬(inverseFrame c.cpu).Contains p → ¬(slot c.cpu 0).Contains p → out.mem.read p = entry.mem.read p

set_option maxRecDepth 19000 in
private theorem inverse_result {base : Val} {c : Invocation base} {s t out : Cpu}
    (entry : InverseAt c s t) (ctx : Context c t)
    (valid : (readLimbs t.mem (slot c.cpu 1).base).value < modulus)
    (done : BlsFpInverse.X86_64.Standard.SerialResult (inverseInvocation entry ctx valid) out) :
    InverseResult c t out := by
  obtain ⟨src,dst,frame,_⟩ := inverse_shapes entry
  have value := done.value
  change (readLimbs out.mem (BlsFpInverse.X86_64.Standard.outputArea t).base).value = BlsFpInverse.X86_64.Standard.inverseValue t at value
  rw [dst, BlsFpInverse.X86_64.Standard.inverseValue, BlsFpInverse.X86_64.Standard.inputValue, src] at value
  have stack : out.regs.get .rsp = (workArea c.cpu).base := by
    have sp := done.stack
    change out.regs.get .rsp = t.regs.get .rsp + 8#64 at sp
    rw [sp, entry.stack, BitVec.sub_add_cancel]
  exact ⟨value, done.pc.trans (nested_return_value entry), stack, done.live, done.preserved,
    fun p f w => done.frame p (fun h => f (frame ▸ h)) (fun h => w (dst ▸ h))⟩

set_option maxRecDepth 19000 in
theorem inverse_pair {base : Val} {c d : Invocation base} (same : SamePublic c d) {s t a b : Cpu}
    (first : InverseAt c s a) (second : InverseAt d t b) (left : Context c a) (right : Context d b)
    (reducedS : (readLimbs a.mem (slot c.cpu 1).base).value < modulus)
    (reducedT : (readLimbs b.mem (slot d.cpu 1).base).value < modulus) :
    ∃ outC outD events, events.length ≤ BlsFpInverse.X86_64.Standard.instructionBound ∧
      LinkedReplay (family base) c.authority a events outC ∧ LinkedReplay (family base) d.authority b events outD ∧
      InverseResult c a outC ∧ InverseResult d b outD := by
  let p := inverseInvocation first left reducedS
  let q := inverseInvocation second right reducedT
  obtain ⟨srcA,dstA,_,_⟩ := inverse_shapes first
  obtain ⟨srcB,dstB,_,_⟩ := inverse_shapes second
  have pub : BlsFpInverse.X86_64.Standard.SamePublic p q := by
    refine ⟨?_, ?_, ?_, (nested_return_value first).trans (nested_return_value second).symm⟩
    · change a.regs.get .rsp = b.regs.get .rsp
      rw [first.stack, second.stack, work_address, work_address, same.stack]
    · change (BlsFpInverse.X86_64.Standard.inputArea a).base = (BlsFpInverse.X86_64.Standard.inputArea b).base
      rw [srcA, srcB, slot_public same 1]
    · change (BlsFpInverse.X86_64.Standard.outputArea a).base = (BlsFpInverse.X86_64.Standard.outputArea b).base
      rw [dstA, dstB, slot_public same 0]
  obtain ⟨outC,outD,events,bound,runC,runD,valueC,valueD⟩ := BlsFpInverse.X86_64.Standard.paired pub
  exact ⟨outC,outD,events,bound,lift_authority (lift_inverse runC),lift_authority (lift_inverse runD),
    inverse_result first left reducedS valueC, inverse_result second right reducedT valueD⟩

end Crypto.BlsFp2Sqrt.X86_64
