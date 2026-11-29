import Proofs.HKDFSHA256.RISCV64ExpandExecution
import Proofs.HKDFSHA256.RISCV64ExpandTraceFragments

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference
open Crypto.HMACSHA256.RISCV64 (runOpsEvents routineAddress finish_same_trace setPC_reg)

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

private theorem tag_keeps (s : CPU) (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) :
    (tagState s).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r
    rw [reg_zero, reg_zero]
  · simp only [tagState, reg_advance, reg_put, reg_write, if_neg zero, if_neg no5, if_neg no6]

private theorem later_keeps (s : CPU) (r : Reg) (no5 : r ≠ 5) :
    (headerState s false).reg r = s.reg r := by
  by_cases zero : r = 0
  · subst r
    rw [reg_zero, reg_zero]
  · simp only [headerState, Bool.false_eq_true, if_false, reg_advance, reg_put, reg_write, if_neg zero, if_neg no5]

theorem InnerObservations.same_trace {base a b s t headA headB prkA prkB infoA infoB n m i xs ys}
    (left : InnerObservations base a s headA infoA i xs)
    (right : InnerObservations base b t headB infoB i ys)
    (invA : LoopInvariant base a s headA prkA infoA n i)
    (invB : LoopInvariant base b t headB prkB infoB m i)
    (same : ExpandPublic a b prkA infoA prkB infoB n m) (stack : localStack s = localStack t) : xs = ys := by
  have pc := invA.pc.trans invB.pc.symm
  have sp := invA.sp.trans (stack.trans invB.sp.symm)
  have scratch := invA.scratch.trans (same.scratchAddress.trans invB.scratch.symm)
  have length := invA.lengthValue.trans ((congrArg (BitVec.ofNat 64) same.length).trans invB.lengthValue.symm)
  have produced := invA.produced.trans invB.produced.symm
  have count := invA.infoLength.trans ((congrArg (BitVec.ofNat 64) same.infoCount).trans invB.infoLength.symm)
  have counter := invA.counter.trans invB.counter.symm
  have branch : (loopState headA).pc = (loopState headB).pc := by
    change headA.pc + BitVec.ofNat 64 (if (headA.reg 21#5).toNat ≤ (headA.reg 24#5).toNat then 248 else 4) =
      headB.pc + BitVec.ofNat 64 (if (headB.reg 21#5).toNat ≤ (headB.reg 24#5).toNat then 248 else 4)
    rw [pc, length, produced]
  have tagPC : (tagState (loopState headA)).pc = (tagState (loopState headB)).pc := by
    change (loopState headA).pc + BitVec.ofNat 64 (if headA.reg 22#5 = 1#64 then 16 else 38) =
      (loopState headB).pc + BitVec.ofNat 64 (if headB.reg 22#5 = 1#64 then 16 else 38)
    rw [branch, counter]
  have tagScratch : (tagState (loopState headA)).reg 19#5 = (tagState (loopState headB)).reg 19#5 := by
    rw [tag_keeps _ _ (by decide) (by decide), tag_keeps _ _ (by decide) (by decide)]
    exact scratch
  have tagSP : (tagState (loopState headA)).reg 2#5 = (tagState (loopState headB)).reg 2#5 := by
    rw [tag_keeps _ _ (by decide) (by decide), tag_keeps _ _ (by decide) (by decide)]
    exact sp
  let stageA := tagState (loopState headA)
  let stageB := tagState (loopState headB)
  have earlier : runOpsEvents previousCode (headerState stageA false) =
      runOpsEvents previousCode (headerState stageB false) := by
    apply previous_agree
    · exact congrArg (· + 14#64) tagPC
    · rw [later_keeps _ _ (by decide), later_keeps _ _ (by decide)]
      exact tagSP
    · rw [later_keeps _ _ (by decide), later_keeps _ _ (by decide)]
      exact tagScratch
  have header := headers_agree (decide (i = 0)) tagPC tagScratch
  have init := loop_agree pc
  have tag := tag_agree branch (show (loopState headA).reg 19#5 = (loopState headB).reg 19#5 from scratch)
    (show (loopState headA).reg 23#5 = (loopState headB).reg 23#5 from count)
  have pad : (iterationPad a i).base = (iterationPad b i).base := by
    change a.scratch.base + BitVec.ofNat 64 (iterationPadOffset i) =
      b.scratch.base + BitVec.ofNat 64 (iterationPadOffset i)
    rw [same.scratchAddress]
  rw [left.shape, right.shape, init, tag, stack, pad]
  by_cases first : i = 0
  · simp only [first, if_true, decide_true] at header ⊢
    rw [header]
  · simp only [if_neg first, decide_eq_false_iff_not.mpr first, Bool.false_eq_true, if_false] at header ⊢
    rw [header, earlier]

theorem OutputTrace.same_trace {base a b s t readyA readyB n m i xs ys}
    (left : OutputTrace base a s readyA n i xs) (right : OutputTrace base b t readyB m i ys)
    (length : n = m) (out : a.output.base = b.output.base) (stack : localStack s = localStack t)
    (pc : readyA.pc = readyB.pc) (len : readyA.reg 21#5 = readyB.reg 21#5)
    (done : readyA.reg 24#5 = readyB.reg 24#5) : xs = ys := by
  have amount := output_amount_agree pc
  have amountPC : (amountState readyA).pc = (amountState readyB).pc := by
    change readyA.pc + BitVec.ofNat 64 (if (readyA.reg 21#5 - readyA.reg 24#5).toNat < 32 then 14 else 12) =
      readyB.pc + BitVec.ofNat 64 (if (readyB.reg 21#5 - readyB.reg 24#5).toNat < 32 then 14 else 12)
    rw [pc, len, done]
  have args : left.setup = right.setup := by
    have cut : n - 32 * i = m - 32 * i := congrArg (fun k => k - 32 * i) length
    rw [left.arguments.shape, right.arguments.shape, amount, cut]
    by_cases small : m - 32 * i < 32
    · simp only [if_pos small]
      rw [output_args_agree amountPC]
    · simp only [if_neg small]
      rw [output_cap_agree amountPC, output_args_agree
        (show (capAmount (amountState readyA)).pc = (capAmount (amountState readyB)).pc from congrArg (· + 2#64) amountPC)]
  have dest : (blockOutputSlice a n i).base = (blockOutputSlice b m i).base := by
    change a.output.base + BitVec.ofNat 64 (24 + 32 * i) = b.output.base + BitVec.ofNat 64 (24 + 32 * i)
    rw [out]
  have count : min (n - 32 * i) 32 = min (m - 32 * i) 32 := congrArg (fun k => min (k - 32 * i) 32) length
  rw [left.shape, right.shape, args, stack, dest, count, counter_step_agree (left.endPC.trans right.endPC.symm)]

theorem BlockTrace.same_trace {base a b s t headA headB prkA prkB infoA infoB n m i xs ys}
    (left : BlockTrace base a s headA prkA infoA n i xs)
    (right : BlockTrace base b t headB prkB infoB m i ys)
    (invA : LoopInvariant base a s headA prkA infoA n i)
    (invB : LoopInvariant base b t headB prkB infoB m i)
    (same : ExpandPublic a b prkA infoA prkB infoB n m) (stack : localStack s = localStack t) : xs = ys := by
  have inner := left.inputTrace.same_trace right.inputTrace invA invB same stack
  have scratchA : left.message.reg 19#5 = a.scratch.base :=
    (left.formatted.kept _ (by decide) (by decide) (by decide) (by decide)).trans invA.scratch
  have scratchB : right.message.reg 19#5 = b.scratch.base :=
    (right.formatted.kept _ (by decide) (by decide) (by decide) (by decide)).trans invB.scratch
  have argsA := make_finish_arguments left.formatted.pc left.formatted.sp scratchA
  have argsB := make_finish_arguments right.formatted.pc right.formatted.sp scratchB
  have helper := finish_same_trace left.hmacTrace right.hmacTrace rfl
    (argsA.sp.trans (stack.trans argsB.sp.symm))
    (argsA.source.trans ((congrArg (· + 8#64) same.scratchAddress).trans argsB.source.symm))
    (argsA.keyPtr.trans (stack.trans argsB.keyPtr.symm))
    (argsA.digest.trans ((congrArg (· + 64#64) stack).trans argsB.digest.symm))
    rfl (by simp only [hkdfBlockInner_size, same.infoCount])
  have lenA : left.digest.reg 21#5 = BitVec.ofNat 64 n := (left.finished.kept ⟨2, by decide⟩).trans invA.lengthValue
  have lenB : right.digest.reg 21#5 = BitVec.ofNat 64 m := (right.finished.kept ⟨2, by decide⟩).trans invB.lengthValue
  have doneA : left.digest.reg 24#5 = BitVec.ofNat 64 (32 * i) := (left.finished.kept ⟨5, by decide⟩).trans invA.produced
  have doneB : right.digest.reg 24#5 = BitVec.ofNat 64 (32 * i) := (right.finished.kept ⟨5, by decide⟩).trans invB.produced
  have copy := left.outputTrace.same_trace right.outputTrace same.length same.outputAddress stack
    (left.finished.pc.trans right.finished.pc.symm)
    (lenA.trans ((congrArg (BitVec.ofNat 64) same.length).trans lenB.symm)) (doneA.trans doneB.symm)
  rw [left.shape, right.shape, inner, finish_args_agree (left.formatted.pc.trans right.formatted.pc.symm), helper, copy]

end Crypto.HKDFSHA256.RISCV64
