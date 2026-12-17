import Proofs.BlsG2Uncompress.ARMDispatchTrace
import Proofs.BlsG2Uncompress.ARMRejectHeader

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

private theorem reject_pc {base : Address} {s t : State} (dispatched : Dispatched base s t)
    (invalid : (wireHeader s).getLsbD 7 = false) : t.pc = base + BitVec.ofNat 64 0x2f0 := by
  simpa only [lane, invalid, Bool.false_eq_true, if_false, laneOffset] using dispatched.cursor.pc

theorem paired_invalid_header {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (invalid : (wireHeader a.cpu).getLsbD 7 = false) :
    ∃ outA outB trace, trace.length ≤ 22 ∧
      LinkedExecution (imageAt base) a.cpu trace outA ∧
      LinkedExecution (imageAt base) b.cpu trace outB ∧ RejectedHeader a outA ∧ RejectedHeader b outB := by
  obtain ⟨s, t, pre, bound, pathA, pathB, visitA, visitB⟩ := paired_dispatch a b same
  have other : (wireHeader b.cpu).getLsbD 7 = false := same_wire_header same ▸ invalid
  have pcA := reject_pc visitA invalid
  have pcB := reject_pc visitB other
  obtain ⟨lastA, factsA⟩ := reject_untouched a s pcA visitA.cursor.stack visitA.cursor.live
    visitA.memory (visitA.context.loaded .wrapper)
  obtain ⟨lastB, factsB⟩ := reject_untouched b t pcB visitB.cursor.stack visitB.cursor.live
    visitB.memory (visitB.context.loaded .wrapper)
  have stack : s.sp = t.sp :=
    visitA.cursor.stack.trans ((congrArg (· - 496#64) same.stack).trans visitB.cursor.stack.symm)
  have trace : returnEvents s.pc s.sp (a.cpu.readReg64 .lr) =
      returnEvents t.pc t.sp (b.cpu.readReg64 .lr) := by
    rw [pcA, pcB, stack, same.returnAddress]
  refine ⟨_, _, pre ++ _, ?_, pathA.append lastA, pathB.append (trace.symm ▸ lastB), factsA, factsB⟩
  rw [List.length_append]
  change pre.length + 9 ≤ 22
  omega

#print axioms paired_invalid_header

end Crypto.BlsG2Uncompress.ARM64
