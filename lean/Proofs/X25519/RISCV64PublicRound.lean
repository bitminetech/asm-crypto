import Proofs.X25519.RISCV64RoundReplay
import Proofs.X25519.RISCV64PublicCalls
import Proofs.X25519.RISCV64TopOperands

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem mask_events_agree {s t : CPU} (i : Fin 255) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (idxA : s.reg 19 = BitVec.ofNat 64 i.val) (idxB : t.reg 19 = BitVec.ofNat 64 i.val) :
    symbolicTrace swapMaskCode s = symbolicTrace swapMaskCode t := by
  have addrA := (address_effect s i idxA).1
  have addrB := (address_effect t i idxB).1
  have sameAddr : (run selectAddress s).reg 5 = (run selectAddress t).reg 5 := by
    rw [addrA, addrB, limbAddress, limbAddress, sp]
  change ([Access.fetch s.pc 4] :: [Access.fetch (s.pc + 4) 2] :: [Access.fetch (s.pc + 4 + 2) 2] ::
      [Access.fetch (s.pc + 4 + 2 + 2) 4, Access.read ((run selectAddress s).reg 5 + 0) .double] :: _) =
    ([Access.fetch t.pc 4] :: [Access.fetch (t.pc + 4) 2] :: [Access.fetch (t.pc + 4 + 2) 2] ::
      [Access.fetch (t.pc + 4 + 2 + 2) 4, Access.read ((run selectAddress t).reg 5 + 0) .double] :: _)
  rw [sameAddr]
  simp only [List.cons.injEq, pc, true_and]
  change symbolicTrace ([shiftLimb, selectBit] ++ chooseMask) (scalarLoad.step (run selectAddress s)) =
    symbolicTrace ([shiftLimb, selectBit] ++ chooseMask) (scalarLoad.step (run selectAddress t))
  apply pure_trace_agrees (off := 182) (by decide +kernel) _ (no_memory (by decide +kernel))
  have ap := (address_effect s i idxA).2.2.2.2.2
  have bp := (address_effect t i idxB).2.2.2.2.2
  change (run selectAddress s).pc + 4#64 = (run selectAddress t).pc + 4#64
  rw [ap, bp, pc]

structure RoundPositions {base : Addr} (masked swapped worked : CPU) (s : CPU) : Prop where
  maskPC : masked.pc = base + BitVec.ofNat 64 (prepareOffset 0)
  maskSP : masked.reg 2 = s.reg 2
  bitPC : swapped.pc = base + 218#64
  workPC : (remember.step swapped).pc = base + BitVec.ofNat 64 (RISCV64.workPC 0)
  workSP : (remember.step swapped).reg 2 = s.reg 2
  latchPC : worked.pc = base + 398#64

private theorem positions {base : Addr} {s swapped worked : CPU} {key : Nat} {i : Fin 255} {previous : Bool}
    (entry : LoopHead base key i previous s)
    (swap : SwapPair base 0 1 (previous != key.testBit i.val) (run swapMaskCode s) swapped)
    (work : WorkCalls base 0 18 (remember.step swapped) worked) :
    RoundPositions (base := base) (run swapMaskCode s) swapped worked s := by
  have word : s.mem.read64 (limbAddress s i.val) = scalarLimb key (i.val / 64) :=
    entry.scalar ⟨i.val / 64, by have := i.isLt; omega⟩
  obtain ⟨_, _, _, stack, _, pos⟩ := swap_mask_effect s i key previous entry.counter entry.prior word
  have start : (run swapMaskCode s).pc = base + BitVec.ofNat 64 (prepareOffset 0) := by
    rw [pos, entry.pc, BitVec.add_assoc]
    rfl
  have atRemember : swapped.pc = base + 218#64 := by rw [swap.ret, BitVec.add_assoc]; rfl
  have atWork : (remember.step swapped).pc = base + BitVec.ofNat 64 (workPC 0) := by
    change swapped.pc + 2#64 = _
    rw [atRemember, BitVec.add_assoc]
    rfl
  have nextStack := (remember_keeps swapped 2 (by decide)).trans ((swap.saved 2 (by simp [holdsWorkRegister])).trans stack)
  exact ⟨start, stack, atRemember, atWork, nextStack, work.last_pc atWork⟩

theorem RoundRun.paired {base : Addr} {s t a b : CPU} {keyA keyB : Nat} {i : Fin 255} {prevA prevB : Bool}
    (runA : RoundRun base s a keyA i prevA) (runB : RoundRun base t b keyB i prevB)
    (entryA : LoopHead base keyA i prevA s) (entryB : LoopHead base keyB i prevB t)
    (even : base.toNat % 2 = 0) (sp : s.reg 2 = t.reg 2)
    (imA : NativeImages base s) (imB : NativeImages base t) (areaA : InverseArea s) (areaB : InverseArea t) :
    ∃ events, NativePath base s events a ∧ NativePath base t events b ∧ events.length ≤ 4800 := by
  obtain ⟨aSwap, aWork, aPair, aFields, doneA⟩ := runA.parts
  obtain ⟨bSwap, bWork, bPair, bFields, doneB⟩ := runB.parts
  have p := positions entryA aPair aFields
  have q := positions entryB bPair bFields
  have aMask := top_fragment (ops := swapMaskCode) (by decide +kernel) entryA.pc
    (imA.grants .top even) (mask_rights areaA i entryA.counter)
  have bMask := top_fragment (ops := swapMaskCode) (by decide +kernel) entryB.pc
    (imB.grants .top even) (mask_rights areaB i entryB.counter)
  have sameMask := mask_events_agree i (entryA.pc.trans entryB.pc.symm) sp entryA.counter entryB.counter
  obtain ⟨_, aX, bX, countSwap⟩ := aPair.paired bPair p.maskPC q.maskPC even
    (p.maskSP.trans (sp.trans q.maskSP.symm)) (aMask.images imA) (bMask.images imB)
    (areaA.keep aMask p.maskSP) (areaB.keep bMask q.maskSP) rfl rfl rfl
  have aRemember := top_fragment (ops := [remember]) (by decide +kernel) p.bitPC
    ((aX.images (aMask.images imA)).grants .top even) (by exact ⟨rfl, trivial⟩)
  have bRemember := top_fragment (ops := [remember]) (by decide +kernel) q.bitPC
    ((bX.images (bMask.images imB)).grants .top even) (by exact ⟨rfl, trivial⟩)
  have aFront := aMask.append (aX.append aRemember)
  have bFront := bMask.append (bX.append bRemember)
  have agreeBit : symbolicTrace [remember] aSwap = symbolicTrace [remember] bSwap := by
    change [[Access.fetch aSwap.pc 2]] = [[Access.fetch bSwap.pc 2]]
    rw [p.bitPC, q.bitPC]
  obtain ⟨_, aY, bY, countFields⟩ := aFields.paired bFields p.workPC q.workPC even
    (p.workSP.trans (sp.trans q.workSP.symm)) (aFront.images imA) (bFront.images imB)
    (areaA.keep aFront p.workSP) (areaB.keep bFront q.workSP)
  have aLatch := top_fragment (ops := [decrement, continueRound]) (by decide +kernel) p.latchPC
    ((aY.images (aFront.images imA)).grants .top even) (by exact ⟨rfl, rfl, trivial⟩)
  have bLatch := top_fragment (ops := [decrement, continueRound]) (by decide +kernel) q.latchPC
    ((bY.images (bFront.images imB)).grants .top even) (by exact ⟨rfl, rfl, trivial⟩)
  have agreeLatch : symbolicTrace [decrement, continueRound] aWork = symbolicTrace [decrement, continueRound] bWork := by
    change [[Access.fetch aWork.pc 2], [Access.fetch (aWork.pc + 2) 4]] =
      [[Access.fetch bWork.pc 2], [Access.fetch (bWork.pc + 2) 4]]
    rw [p.latchPC, q.latchPC]
  rw [doneA, doneB]
  refine ⟨_, aFront.append (aY.append aLatch), ?_, ?_⟩
  · rw [sameMask, agreeBit, agreeLatch]
    exact bFront.append (bY.append bLatch)
  · simp only [List.length_append, symbolic_trace_count, List.length_cons, List.length_nil]
    have maskCount : swapMaskCode.length = 8 := by decide +kernel
    omega

theorem LoopRun.paired {base : Addr} {s t a b : CPU} {keyA keyB n : Nat} {prevA prevB lastA lastB : Bool}
    (one : LoopRun base keyA n prevA s lastA a) (two : LoopRun base keyB n prevB t lastB b) (fit : n < 255)
    (entryA : LoopHead base keyA ⟨n, fit⟩ prevA s) (entryB : LoopHead base keyB ⟨n, fit⟩ prevB t)
    (even : base.toNat % 2 = 0) (sp : s.reg 2 = t.reg 2)
    (imA : NativeImages base s) (imB : NativeImages base t) (areaA : InverseArea s) (areaB : InverseArea t) :
    ∃ events, NativePath base s events a ∧ NativePath base t events b ∧ events.length ≤ (n + 1) * 4800 := by
  induction one generalizing t b prevB lastB with
  | last headA =>
    cases two with
    | last headB => exact headA.paired headB entryA entryB even sp imA imB areaA areaB
  | @more n prevA lastA s midA a fits headA tailA ih =>
    cases two with
    | more _ headB tailB =>
      obtain ⟨_, aFront, bFront, headCount⟩ := headA.paired headB entryA entryB even sp imA imB areaA areaB
      have next {u v : CPU} {k : Nat} {old : Bool} (start : LoopHead base k ⟨n+1, fits⟩ old u)
          (round : RoundRun base u v k ⟨n+1, fits⟩ old) :
          LoopHead base k ⟨n, by omega⟩ (k.testBit (n+1)) v :=
        ⟨by simpa only [if_pos (show 0 < n+1 by omega)] using round.pc,
          round.counter.trans (predecessor n fits), round.prior, round.stack ▸ start.reserved,
          fun j => (round.scalar j).trans (start.scalar j)⟩
      obtain ⟨_, aTail, bTail, tailCount⟩ := ih tailB (by omega) (next entryA headA) (next entryB headB)
        (headA.stack.trans (sp.trans headB.stack.symm)) (aFront.images imA) (bFront.images imB)
        (areaA.keep aFront headA.stack) (areaB.keep bFront headB.stack)
      refine ⟨_, aFront.append aTail, bFront.append bTail, ?_⟩
      rw [List.length_append]
      omega

end Crypto.X25519.Ladder.RISCV64
