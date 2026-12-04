import Proofs.X25519.X86PublicCallees
import Proofs.X25519.X86EventCount

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Ladder.ARM64 (workSite workAt)

theorem WorkCalls.paired {base : Val} {scopeA scopeB : BorrowScope} {a b : Authority}
    {s t outA outB : Cpu} {index n : Nat}
    (one : WorkCalls base a index n s outA) (two : WorkCalls base b index n t outB)
    (pcA : s.rip = base + BitVec.ofNat 64 (fieldPC index))
    (pcB : t.rip = base + BitVec.ofNat 64 (fieldPC index))
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (readyA : WorkReady base a s) (readyB : WorkReady base b t)
    (heldA : ImageScope base scopeA) (heldB : ImageScope base scopeB) :
    ∃ trace, NativeReplay base scopeA a s trace outA ∧ NativeReplay base scopeB b t trace outB ∧ trace.length ≤ n * 256 := by
  induction one generalizing t outB with
  | nil => cases two; exact ⟨[], .nil _, .nil _, by simp⟩
  | @cons idx n first midA outA inside jobA tailA ih =>
    cases two with
    | cons _ jobB tailB =>
      let site := workSite ⟨idx, inside⟩
      let job := workAt ⟨idx, inside⟩
      have plan := work_location ⟨idx, inside⟩
      have begins (u : Cpu) (h : u.rip = base + BitVec.ofNat 64 (fieldPC idx)) :
          u.rip = base + BitVec.ofNat 64 (prepareOffset site) := by
        rw [fieldPC, dif_pos inside] at h
        exact h
      have nextAt {u ou : Cpu} (effect : WorkResult base site job u ou) :
          ou.rip = base + BitVec.ofNat 64 (fieldPC (idx + 1)) := by
        rw [effect.pc, BitVec.add_assoc, ← BitVec.ofNat_add, plan.2]
      have startA := begins first pcA
      have startB := begins t pcB
      have preludeA := native_call site startA readyA heldA.main (work_valid_target readyA plan.1)
      have preludeB := native_call site startB readyB heldB.main (work_valid_target readyB plan.1)
      have sameCall := invocation_events_agree site startA startB readyA readyB stack
      obtain ⟨traceA, bodyA⟩ := jobA.native
      obtain ⟨traceB, bodyB⟩ := jobB.native
      have sameBody := work_trace_agrees jobA.effect jobB.effect bodyA bodyB plan.1 stack
      have nextStack := jobA.effect.sp.trans (stack.trans jobB.effect.sp.symm)
      obtain ⟨rest, aRest, bRest, count⟩ := ih tailB (nextAt jobA.effect) (nextAt jobB.effect) nextStack
        (jobA.effect.ready readyA) (jobB.effect.ready readyB)
      refine ⟨_, preludeA.append ((of_work bodyA (heldA.leaf job)).append aRest), ?_, ?_⟩
      · rw [sameCall, sameBody]
        exact preludeB.append ((of_work bodyB (heldB.leaf job)).append bRest)
      · simp only [List.length_append]
        have firstCount := invocation_event_count site first
        have leafCount := work_event_count bodyA
        omega

theorem SwapPair.paired {base : Val} {scopeA scopeB : BorrowScope} {a b : Authority}
    {s t outA outB : Cpu} {i j : Fin 24} {swapA swapB : Bool}
    (one : SwapPair base a i j swapA s outA) (two : SwapPair base b i j swapB t outB)
    (x : argumentsAt i = ⟨.cswap, [.x2, .x3], true⟩)
    (z : argumentsAt j = ⟨.cswap, [.z2, .z3], true⟩)
    (adjacent : callOffset i + 5 = prepareOffset j)
    (pcA : s.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (pcB : t.rip = base + BitVec.ofNat 64 (prepareOffset i))
    (readyA : WorkReady base a s) (readyB : WorkReady base b t)
    (same : s.regs.get .rsp = t.regs.get .rsp) (heldA : ImageScope base scopeA) (heldB : ImageScope base scopeB) :
    ∃ events, NativeReplay base scopeA a s events outA ∧ NativeReplay base scopeB b t events outB ∧ events.length ≤ 124 := by
  obtain ⟨aMid, aFirst, aSecond, ⟨xs, aX⟩, zs, aZ⟩ := one.calls
  obtain ⟨bMid, bFirst, bSecond, ⟨_, bX⟩, _, bZ⟩ := two.calls
  have jumpA := native_call i pcA readyA heldA.main (valid_swap_target x readyA)
  have jumpB := native_call i pcB readyB heldB.main (valid_swap_target x readyB)
  have prelude := invocation_events_agree i pcA pcB readyA readyB same
  have body := swaps_trace_agree aFirst bFirst aX bX x same
  have middleEq : aMid.regs.get .rsp = bMid.regs.get .rsp := aFirst.sp.trans (same.trans bFirst.sp.symm)
  have nextA := aFirst.ready readyA
  have nextB := bFirst.ready readyB
  have position {u mid : Cpu} {swap : Bool} (call : SwapCall base i .x2 .x3 swap u mid) :
      mid.rip = base + BitVec.ofNat 64 (prepareOffset j) := by
    rw [call.pc, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]
  have atA := position aFirst
  have atB := position bFirst
  have afterA := native_call j atA nextA heldA.main (valid_swap_target z nextA)
  have afterB := native_call j atB nextB heldB.main (valid_swap_target z nextB)
  have prep := invocation_events_agree j atA atB nextA nextB middleEq
  have tail := swaps_trace_agree aSecond bSecond aZ bZ z middleEq
  refine ⟨_, jumpA.append ((of_swap aX heldA.swap).append (afterA.append (of_swap aZ heldA.swap))), ?_, ?_⟩
  · rw [prelude, body, prep, tail]
    exact jumpB.append ((of_swap bX heldB.swap).append (afterB.append (of_swap bZ heldB.swap)))
  · simp only [List.length_append]
    have preCount := invocation_event_count i s
    have postCount := invocation_event_count j aMid
    have xCount := swap_event_count aX
    have zCount := swap_event_count aZ
    omega

end Crypto.X25519.Ladder.X86_64
