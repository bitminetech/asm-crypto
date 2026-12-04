import Proofs.X25519.X86PublicRound
import Proofs.X25519.X86AffineFrame
import Proofs.X25519.X86InverseTransfer
import Proofs.X25519.X86ReductionReplay
import Proofs.X25519Invert.X86PublicBoundary

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Invert.X86_64 (boundaryEvents)
open Crypto.Keccak256 (byteLength)

theorem LoopRun.last_pc {base : Val} {a : Authority} {scalar n : Nat} {s out : Cpu}
    {previous last : Bool} (run : LoopRun base a scalar n previous s last out) : out.rip = base + 809#64 := by
  induction run with
  | last round => exact round.pc
  | more _ _ _ ih => exact ih

theorem LoopRun.last_ready {base : Val} {a : Authority} {scalar n : Nat} {s out : Cpu}
    {previous last : Bool} (run : LoopRun base a scalar n previous s last out) : WorkReady base a out := by
  induction run with
  | last round => exact round.ready
  | more _ _ _ ih => exact ih

private theorem target_inverse {base : Val} {a : Authority} {s out : Cpu} (call : InverseCall base a s out) :
    canonical (calleeAddress base inverseSite) = true := by
  have picked := (call.rights.caller.code 0 (by decide +kernel)).1
  change canonical (inverseBase base + BitVec.ofNat 64 0) = true at picked
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using picked

private theorem final_mask_ready {base : Val} {a : Authority} {s : Cpu} {last : Bool}
    (ready : WorkReady base a s) (prior : s.regs.get .r13 = BitVec.ofNat 64 last.toNat) :
    WorkReady base a (execute finalMask s) ∧ (execute finalMask s).regs.get .rsp = s.regs.get .rsp := by
  obtain ⟨registers, _, mem, live⟩ := final_mask s ready.live last prior
  have sp : (execute finalMask s).regs.get .rsp = s.regs.get .rsp := by
    rw [registers, Regs.get_set_ne _ _ _ _ (by decide)]
  exact ⟨ready.same_state mem sp live, sp⟩

private theorem after_mask_pc {base : Val} {a : Authority} {s : Cpu} {last : Bool}
    (ready : WorkReady base a s) (prior : s.regs.get .r13 = BitVec.ofNat 64 last.toNat)
    (pc : s.rip = base + 809#64) :
    (execute finalMask s).rip = base + BitVec.ofNat 64 (prepareOffset 20) := by
  rw [(final_mask s ready.live _ prior).2.1, pc, BitVec.add_assoc]
  rfl

private theorem inverse_prefix_pc {base : Val} {a : Authority} {s out : Cpu} {last : Bool}
    (run : SwapPair base a 20 21 last s out) :
    out.rip = base + BitVec.ofNat 64 (prepareOffset inverseSite) := by
  rw [run.pc, BitVec.add_assoc]
  rfl

theorem InverseCall.events_agree {base : Val} {a b : Authority} {s t outA outB : Cpu}
    (left : InverseCall base a s outA) (right : InverseCall base b t outB)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    boundaryEvents (called inverseSite s) = boundaryEvents (called inverseSite t) := by
  have arg0 : (argumentsAt inverseSite).localSlots[0]? = some .temp := rfl
  have arg1 : (argumentsAt inverseSite).localSlots[1]? = some .z2 := rfl
  have pc := left.entry.nativePC.trans right.entry.nativePC.symm
  have sp := left.entry.same_stack right.entry stack
  have input := left.entry.same_argument right.entry stack 1 .z2 arg1
  have output := left.entry.same_argument right.entry stack 0 .temp arg0
  have ret := left.entry.link.trans right.entry.link.symm
  exact Crypto.X25519.Invert.X86_64.boundary_public ⟨pc, sp, input, output, ret⟩
    left.entry.live right.entry.live left.images right.images left.rights right.rights
    left.table right.table left.regions right.regions left.entry.nativePC right.entry.nativePC

theorem AffineBody.paired {base : Val} {scopeA scopeB : BorrowScope} {a b : Authority} {s t outA outB : Cpu}
    (one : AffineBody base a s outA) (two : AffineBody base b t outB)
    (startA : LoopStart base a (decodeScalar (scalarWords s).bytes) 254 false (afterInput s))
    (startB : LoopStart base b (decodeScalar (scalarWords t).bytes) 254 false (afterInput t))
    (sameStack : (afterInput s).regs.get .rsp = (afterInput t).regs.get .rsp)
    (heldA : ImageScope base scopeA) (heldB : ImageScope base scopeB) :
    ∃ events, NativeReplay base scopeA a (afterInput s) events (reducedOutput outA) ∧
      NativeReplay base scopeB b (afterInput t) events (reducedOutput outB) ∧ events.length ≤ 1359000 := by
  obtain ⟨aLadder, aSwap, aInv, aLast, aLoop, aExchange, aInverse, aMul⟩ := one.parts
  obtain ⟨bLadder, bSwap, bInv, bLast, bLoop, bExchange, bInverse, bMul⟩ := two.parts
  obtain ⟨_, aPath, bPath, loopCount⟩ := aLoop.paired bLoop (by decide) startA startB sameStack heldA heldB
  have leftMask := native_final_mask aLoop.last_pc aLoop.last_ready heldA.main
  have rightMask := native_final_mask bLoop.last_pc bLoop.last_ready heldB.main
  have aPrev := aLoop.previous_bit
  have bPrev := bLoop.previous_bit
  obtain ⟨aMasked, aMarkedSp⟩ := final_mask_ready aLoop.last_ready aPrev
  obtain ⟨bMasked, bMarkedSp⟩ := final_mask_ready bLoop.last_ready bPrev
  have aMaskPc := after_mask_pc aLoop.last_ready aPrev aLoop.last_pc
  have bMaskPc := after_mask_pc bLoop.last_ready bPrev bLoop.last_pc
  have markedSame := aMarkedSp.trans (aLoop.stack.trans
    (sameStack.trans (bMarkedSp.trans bLoop.stack).symm))
  obtain ⟨_, leftExchange, rightExchange, swapCount⟩ := aExchange.paired bExchange rfl rfl rfl aMaskPc bMaskPc
    aMasked bMasked markedSame heldA heldB
  have aCallPC := inverse_prefix_pc aExchange
  have bCallPC := inverse_prefix_pc bExchange
  have swapSp := aExchange.sp.trans (markedSame.trans bExchange.sp.symm)
  have leftInvCall := native_call inverseSite aCallPC aExchange.granted heldA.main (target_inverse aInverse)
  have rightInvCall := native_call inverseSite bCallPC bExchange.granted heldB.main (target_inverse bInverse)
  have sameInvocation := invocation_events_agree inverseSite aCallPC bCallPC aExchange.granted bExchange.granted swapSp
  have leftInv := of_inverse aInverse.body heldA.inverse (heldA.leaf (.mul .temp .x2 .temp))
  have rightInv := of_inverse bInverse.body heldB.inverse (heldB.leaf (.mul .temp .x2 .temp))
  have sameInverse := aInverse.events_agree bInverse swapSp
  have aAfterInv := aInverse.ready aInverse.entry aExchange.granted
  have bAfterInv := bInverse.ready bInverse.entry bExchange.granted
  have aMulPC : aInv.rip = base + BitVec.ofNat 64 (prepareOffset finalProductSite) := aInverse.pc
  have bMulPC : bInv.rip = base + BitVec.ofNat 64 (prepareOffset finalProductSite) := bInverse.pc
  have afterSp := aInverse.stack.trans (swapSp.trans bInverse.stack.symm)
  have leftMulCall := native_call finalProductSite aMulPC aAfterInv heldA.main (work_valid_target (job := .mul .temp .x2 .temp) aAfterInv rfl)
  have rightMulCall := native_call finalProductSite bMulPC bAfterInv heldB.main (work_valid_target (job := .mul .temp .x2 .temp) bAfterInv rfl)
  have mulPrefix := invocation_events_agree finalProductSite aMulPC bMulPC aAfterInv bAfterInv afterSp
  obtain ⟨_, mulA⟩ := aMul.native
  obtain ⟨_, mulB⟩ := bMul.native
  have bodyEq := work_trace_agrees aMul.effect bMul.effect mulA mulB rfl afterSp
  have first := aPath.append (leftMask.append (leftExchange.append (leftInvCall.append (leftInv.append
    (leftMulCall.append (of_work mulA (heldA.leaf (.mul .temp .x2 .temp))))))))
  have second := bPath.append (rightMask.append (rightExchange.append (rightInvCall.append (rightInv.append
    (rightMulCall.append (of_work mulB (heldB.leaf (.mul .temp .x2 .temp))))))))
  have maskEq : finalMaskEvents aLadder = finalMaskEvents bLadder := by
    simp only [finalMaskEvents, aLoop.last_pc, bLoop.last_pc]
  have reduceA := native_reduction one.pc (aMul.effect.ready aAfterInv) heldA.main
  have reduceB := native_reduction two.pc (bMul.effect.ready bAfterInv) heldB.main
  have productSp := aMul.effect.sp.trans (afterSp.trans bMul.effect.sp.symm)
  have reduceSame := reduction_events_agree one.pc two.pc one.live two.live productSp
  refine ⟨_, first.append reduceA, ?_, ?_⟩
  · dsimp only [first]
    rw [maskEq, sameInvocation, sameInverse, mulPrefix, bodyEq, reduceSame]
    exact second.append reduceB
  · dsimp only [first]
    simp only [List.length_append, finalMaskEvents, reducedEvents, List.length_cons, List.length_nil, straight_event_count]
    have invBound := InverseCount.full_count (called inverseSite aSwap)
    have invPrefix := invocation_event_count inverseSite aSwap
    have mulCall := invocation_event_count finalProductSite aInv
    have mulBound := work_event_count mulA
    have redBound : loadProduct.length + reduction.length ≤ 100 := by decide +kernel
    omega

end Crypto.X25519.Ladder.X86_64
