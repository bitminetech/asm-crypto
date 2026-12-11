import Proofs.BlsFpFromBytes64.X86InitialTrace
import Proofs.BlsFpFromBytes64.X86EntryFacts
import Proofs.BlsFpFromBytes64.X86Tail

namespace Crypto.BlsFpFromBytes64.X86_64

variable {profile : Profile}

open X86
open Crypto.X86_64 (Event)
open Crypto.Kzg.FrFromDigest.X86_64 (observe wrapperShape)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_length public_fragment checkPublicFragment caller_return_public)
open Crypto.HMACSHA256.X86_64 (returnCode)

private theorem dispatch_public {base : Val} (i : Stage) {s t : Cpu} {e f : List Event}
    (pcS : s.rip = base + BitVec.ofNat 64 i.setupOffset)
    (pcT : t.rip = base + BitVec.ofNat 64 i.setupOffset)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (sa : s.ms = none) (tb : t.ms = none)
    (ea : DispatchTrace i s e) (eb : DispatchTrace i t f) : e = f := by
  obtain ⟨one, observedS, rfl⟩ := ea
  obtain ⟨two, observedT, rfl⟩ := eb
  have a := prepare i base s sa pcS
  have b := prepare i base t tb pcT
  have checked : i.arguments.all (fun op => (wrapperShape op.op).isSome) = true := by cases i <;> decide +kernel
  have liveA := a.live.trans sa
  have liveB := b.live.trans tb
  have trace : observations i.arguments s = observations i.arguments t :=
    (public_fragment (known := []) ⟨pcS.trans pcT.symm, by simp⟩
      (by cases i <;> decide +kernel) liveA liveB).1
  have stack : (args i s).regs.get .rsp = (args i t).regs.get .rsp := a.stack.trans (sp.trans b.stack.symm)
  have pc : (args i s).rip = (args i t).rip := a.pc.trans b.pc.symm
  rw [observe_as_ctr _ _ checked observedS, observe_as_ctr _ _ checked observedT, trace, pc, callData, callData, stack]

private theorem child_public {base : Val} (a b : Invocation profile base) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} (i : Stage) (ptrS : Pointers a.cpu s) (ptrT : Pointers b.cpu t)
    (pcS : s.rip = base + BitVec.ofNat 64 i.setupOffset)
    (pcT : t.rip = base + BitVec.ofNat 64 i.setupOffset) (sa : s.ms = none) (tb : t.ms = none) :
    (entered i s).rip = (entered i t).rip ∧
      Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (entered i s) (entered i t) := by
  have one := entered_effect a i s pcS sa
  have two := entered_effect b i t pcT tb
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [ptrS.stack, ptrT.stack, same.stack]
  have dst : s.regs.get .rbx = t.regs.get .rbx := by rw [ptrS.destination, ptrT.destination, same.output]
  refine ⟨one.pc.trans two.pc.symm, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [one.rsp, two.rsp, sp]
  · rw [one.output, two.output]
    cases i <;> simp only [Stage.values, sp, dst]
  · rw [one.left, two.left]
    cases i <;> simp only [Stage.values, sp]
  · rw [one.right, two.right]
    cases i <;> simp only [Stage.values, sp]

private theorem mul_public {base : Val} (a b : Invocation profile base) (same : SamePublic a.cpu b.cpu)
    {s t : Cpu} {e f : List Event} (i : Stage) (ptrS : Pointers a.cpu s) (ptrT : Pointers b.cpu t)
    (pcS : s.rip = base + BitVec.ofNat 64 i.setupOffset)
    (pcT : t.rip = base + BitVec.ofNat 64 i.setupOffset) (sa : s.ms = none) (tb : t.ms = none)
    (ea : MulObservation profile base i s e) (eb : MulObservation profile base i t f) : e = f := by
  obtain ⟨eHead, eTail, aHead, aTail, rfl⟩ := ea.observed
  obtain ⟨fHead, fTail, bHead, bTail, rfl⟩ := eb.observed
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [ptrS.stack, ptrT.stack, same.stack]
  have before := dispatch_public i pcS pcT sp sa tb aHead bHead
  have child := child_public a b same i ptrS ptrT pcS pcT sa tb
  have compute := mul_public_trace ea.inputs eb.inputs child.2
  rw [before, aTail, bTail, compute]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 8500000 in
theorem body_public {base : Val} (a b : Invocation profile base) (same : SamePublic a.cpu b.cpu)
    {e f : List Event} (ea : BodyObservation a e) (eb : BodyObservation b f) : e = f := by
  obtain ⟨headA, lowA, highA, callA, addA, eInit, eLow, eHigh, eCall, eAdd, rfl⟩ := ea.observed
  obtain ⟨headB, lowB, highB, callB, addB, fInit, fLow, fHigh, fCall, fAdd, rfl⟩ := eb.observed
  have check : (capture ++ loadInput).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have initial : headA = headB := by
    rw [observe_as_ctr _ _ check eInit, observe_as_ctr _ _ check fInit]
    exact initialized_trace_public same a.live b.live
  have facts (c : Invocation profile base) : Pointers c.cpu (initialized c.cpu) ∧
      (initialized c.cpu).rip = base + BitVec.ofNat 64 Stage.low.setupOffset ∧ (initialized c.cpu).ms = none := by
    have h := initialized_facts c
    refine ⟨⟨h.stack, h.destination⟩, ?_, h.live.trans c.live⟩
    rw [h.pc, c.pc]
    rfl
  obtain ⟨ap, ca, la⟩ := facts a
  obtain ⟨bp, cb, lb⟩ := facts b
  have low := mul_public a b same .low ap bp ca cb la lb eLow fLow
  have high := mul_public a b same .high ea.lowPointers eb.lowPointers ea.lowPC eb.lowPC ea.lowLive eb.lowLive eHigh fHigh
  have sp : (afterHigh profile a.cpu).regs.get .rsp = (afterHigh profile b.cpu).regs.get .rsp := by
    rw [ea.highPointers.stack, eb.highPointers.stack, same.stack]
  have routed := dispatch_public .sum ea.highPC eb.highPC sp ea.highLive eb.highLive eCall fCall
  have entered := child_public a b same .sum ea.highPointers eb.highPointers ea.highPC eb.highPC ea.highLive eb.highLive
  have atAdd := (entered_effect a .sum (afterHigh profile a.cpu) ea.highPC ea.highLive).pc
  have addition := Crypto.BlsFpAdd.X86_64.Standard.entry_public eAdd fAdd
    (entered_effect a .sum _ ea.highPC ea.highLive).live (entered_effect b .sum _ eb.highPC eb.highLive).live
    ⟨entered.1, entered.2.left, entered.2.right, entered.2.result, entered.2.stack⟩ atAdd
  rw [initial, low, high, routed, addition]

theorem tail_public {base : Val} (a b : Invocation profile base) (same : SamePublic a.cpu b.cpu)
    (factsA : BodyResult a (afterSum profile a.cpu)) (factsB : BodyResult b (afterSum profile b.cpu))
    {e f : List Event} (left : observe (returnCode 152 7) (afterSum profile a.cpu) = some e)
    (right : observe (returnCode 152 7) (afterSum profile b.cpu) = some f) : e = f := by
  have check : (returnCode 152 7).all (fun op => (wrapperShape op.op).isSome) = true := by decide +kernel
  rw [observe_as_ctr _ _ check left, observe_as_ctr _ _ check right]
  have pc := factsA.pc.trans factsB.pc.symm
  have sp : (afterSum profile a.cpu).regs.get .rsp = (afterSum profile b.cpu).regs.get .rsp := by
    rw [factsA.stack, factsB.stack, same.stack]
  exact caller_return_public 152 7 pc sp factsA.live factsB.live

end Crypto.BlsFpFromBytes64.X86_64
