import Proofs.X25519.X86RoundReplay
import Proofs.X25519.X86PublicNested

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

private structure RoundPositions (base : Val) (a : Authority) (body swapped worked : Cpu) : Prop where
  marker : body.rip = base + BitVec.ofNat 64 (prepareOffset 0)
  atRemember : swapped.rip = base + 303#64
  atFields : (step rememberBit swapped).rip = base + BitVec.ofNat 64 (fieldPC 0)
  atLatch : worked.rip = base + 799#64
  maskedReady : WorkReady base a body
  rememberReady : WorkReady base a (step rememberBit swapped)
  latchReady : WorkReady base a worked
  stack : (step rememberBit swapped).regs.get .rsp = body.regs.get .rsp

private theorem positions {base : Val} {a : Authority} {s swapped worked : Cpu} {key : Nat}
    {prior : Bool} {i : Fin 255} (entry : LoopStart base a key i prior s)
    (swaps : SwapPair base a 0 1 (prior != key.testBit i.val) (execute swapMaskCode s) swapped)
    (work : WorkCalls base a 0 18 (step rememberBit swapped) worked) :
    RoundPositions base a (execute swapMaskCode s) swapped worked := by
  have limb : s.readMem .q (limbAddress s i.val) = scalarLimb key (i.val / 64) :=
    entry.words ⟨i.val / 64, by have := i.isLt; omega⟩
  obtain ⟨_, _, sp, mem, alive, atMask⟩ :=
    swap_mask_effect s entry.ready.live key i prior entry.index entry.bit limb
  have masked := entry.ready.same_state mem sp alive
  have start : (execute swapMaskCode s).rip = base + BitVec.ofNat 64 (prepareOffset 0) := by
    rw [atMask, entry.pc, BitVec.add_assoc]
    rfl
  have atRemember : swapped.rip = base + 303#64 := by
    rw [swaps.pc, BitVec.add_assoc]
    rfl
  have effect := remember_effect swapped swaps.granted.live
  have fieldPC : (step rememberBit swapped).rip = base + BitVec.ofNat 64 (X86_64.fieldPC 0) := by
    rw [effect]
    change swapped.rip + 3 = _
    rw [atRemember, BitVec.add_assoc]
    rfl
  have stack : (step rememberBit swapped).regs.get .rsp = swapped.regs.get .rsp := by
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide)]
  have ready := swaps.granted.same_state (by change (step rememberBit swapped).mem = swapped.mem; rw [effect]) stack ((congrArg Cpu.ms effect).trans swaps.granted.live)
  refine ⟨start, atRemember, fieldPC, ?_, masked, ready, ?_, stack.trans swaps.sp⟩
  · exact work.before_latch fieldPC
  · exact work.granted ready

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem RoundRun.paired {base : Val} {scopeA scopeB : BorrowScope} {a b : Authority}
    {s t outA outB : Cpu} {keyA keyB : Nat} {i : Fin 255} {priorA priorB : Bool}
    (runA : RoundRun base a s outA keyA i priorA) (runB : RoundRun base b t outB keyB i priorB)
    (entryA : LoopStart base a keyA i priorA s) (entryB : LoopStart base b keyB i priorB t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (heldA : ImageScope base scopeA) (heldB : ImageScope base scopeB) :
    ∃ events, NativeReplay base scopeA a s events outA ∧ NativeReplay base scopeB b t events outB ∧ events.length ≤ 5000 := by
  obtain ⟨swapA, workA, pairA, pathA, finishA⟩ := runA.parts
  obtain ⟨swapB, workB, pairB, pathB, finishB⟩ := runB.parts
  have a := positions entryA pairA pathA
  have b := positions entryB pairB pathB
  let limb : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  have wordA : s.readMem .q (limbAddress s i.val) = scalarLimb keyA (i.val / 64) := entryA.words limb
  have wordB : t.readMem .q (limbAddress t i.val) = scalarLimb keyB (i.val / 64) := entryB.words limb
  have maskA := native_mask entryA.pc entryA.ready heldA.main keyA i priorA entryA.index entryA.bit wordA
  have maskB := native_mask entryB.pc entryB.ready heldB.main keyB i priorB entryB.index entryB.bit wordB
  have effectA := swap_mask_effect s entryA.ready.live keyA i priorA entryA.index entryA.bit wordA
  have effectB := swap_mask_effect t entryB.ready.live keyB i priorB entryB.index entryB.bit wordB
  have maskStack := effectA.2.2.1.trans (stack.trans effectB.2.2.1.symm)
  have sameMask := mask_events_agree i (entryA.pc.trans entryB.pc.symm) stack entryA.index entryB.index
    a.maskedReady.live b.maskedReady.live
  obtain ⟨_, leftSwap, rightSwap, swapCount⟩ := pairA.paired pairB rfl rfl rfl a.marker b.marker
    a.maskedReady b.maskedReady maskStack heldA heldB
  have remA := native_remember a.atRemember pairA.granted heldA.main
  have remB := native_remember b.atRemember pairB.granted heldB.main
  have workStack := a.stack.trans (maskStack.trans b.stack.symm)
  obtain ⟨_, leftWork, rightWork, workCount⟩ := pathA.paired pathB a.atFields b.atFields workStack
    a.rememberReady b.rememberReady heldA heldB
  have lastA := native_latch a.atLatch a.latchReady heldA.main
  have lastB := native_latch b.atLatch b.latchReady heldB.main
  rw [finishA, finishB]
  refine ⟨_, maskA.append (leftSwap.append (remA.append (leftWork.append lastA))), ?_, ?_⟩
  · rw [sameMask, a.atRemember, ← b.atRemember, latchEvents, a.atLatch, ← b.atLatch]
    exact maskB.append (rightSwap.append (remB.append (rightWork.append lastB)))
  · simp only [List.length_append, straight_event_count, latchEvents, List.length_cons, List.length_nil]
    have maskCount : swapMaskCode.length ≤ 20 := by decide +kernel
    omega

theorem LoopRun.paired {base : Val} {scopeA scopeB : BorrowScope} {a b : Authority}
    {s t outA outB : Cpu} {keyA keyB n : Nat} {priorA priorB lastA lastB : Bool}
    (runA : LoopRun base a keyA n priorA s lastA outA)
    (runB : LoopRun base b keyB n priorB t lastB outB) (fit : n < 255)
    (entryA : LoopStart base a keyA ⟨n, fit⟩ priorA s) (entryB : LoopStart base b keyB ⟨n, fit⟩ priorB t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (heldA : ImageScope base scopeA) (heldB : ImageScope base scopeB) :
    ∃ events, NativeReplay base scopeA a s events outA ∧ NativeReplay base scopeB b t events outB ∧ events.length ≤ (n + 1) * 5000 := by
  induction runA generalizing t outB priorB lastB with
  | last one =>
    cases runB with
    | last two => exact one.paired two entryA entryB stack heldA heldB
  | @more n priorA lastA s midA outA hn one tailA ih =>
    cases runB with
    | more _ two tailB =>
      obtain ⟨_, aFront, bFront, frontCount⟩ := one.paired two entryA entryB stack heldA heldB
      have positive : 0 < n + 1 := by omega
      have next {authority : Authority} {key : Nat} {p : Bool} {before after : Cpu}
          (old : LoopStart base authority key ⟨n + 1, hn⟩ p before)
          (later : RoundRun base authority before after key ⟨n + 1, hn⟩ p) :
          LoopStart base authority key ⟨n, by omega⟩ (key.testBit (n + 1)) after :=
        ⟨by simpa only [if_pos positive] using later.pc, later.count.trans (count_down n hn),
          later.previousBit, later.ready, fun j => (later.keeps_scalar j).trans (old.words j)⟩
      obtain ⟨_, aTail, bTail, tailCount⟩ := ih tailB (by omega) (next entryA one) (next entryB two)
        (one.sp.trans (stack.trans two.sp.symm))
      refine ⟨_, aFront.append aTail, bFront.append bTail, ?_⟩
      rw [List.length_append]
      omega

end Crypto.X25519.Ladder.X86_64
