import Proofs.BlsFp2Sub.X86Run

namespace Crypto.BlsFp2Sub.X86_64

open Crypto.BlsFp2Add.X86_64 (args callOffset enter keepPointers)
open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses
  caller_enter_public caller_return_public)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state)

private def scalarWrapper (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_accesses (s : Cpu) (i : Instr) (wrapper : scalarWrapper i = true) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s i = ctrAccesses s i := by
  cases i with | mk op len =>
    cases op <;> simp [scalarWrapper] at wrapper
    all_goals rfl

private theorem Replay.observation {s out : Cpu} {base : Val} {a : Authority}
    {bytes : List (Array UInt8)} {ops : List Instr} {e : List Event}
    (run : Replay bytes base a s ops e out) (wrapper : ops.all scalarWrapper = true) :
    e = observations ops s := by
  induction run with
  | nil => rfl
  | @step s _ i tail events data _ _ _ seen _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at wrapper
    rw [wrapper_accesses s i wrapper.1] at seen
    simp only [observations, seen, Option.getD_some, ih wrapper.2]

private theorem args_public (high : Bool) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (args high) s = observations (args high) t := by
  cases high <;>
    simp (config := {decide := true}) [args, observations, ctrAccesses, lea_reg, liveS, liveT, pc,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem remember_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations keepPointers s = observations keepPointers t := by
  have codeForm : keepPointers = [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx] := rfl
  rw [codeForm]
  have noAccess (u : Cpu) (dst src : GPR) : ctrAccesses u (move dst src) = some [] := rfl
  simp (config := {decide := true}) [observations, noAccess, move_effect, liveS, liveT, pc]

private theorem prelude_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observations enter s = observations enter t := by
  let headS := enteredCaller s 8#64 4
  let headT := enteredCaller t 8#64 4
  have stateS := entered_caller_state s 8#64 4
  have stateT := entered_caller_state t 8#64 4
  have headPC : headS.rip = headT.rip := by rw [stateS.2.1, stateT.2.1, pc]
  have headLiveS : headS.ms = none := stateS.1.trans liveS
  have headLiveT : headT.ms = none := stateT.1.trans liveT
  have rememberedPC : (remembered headS).rip = (remembered headT).rip := by simp only [remembered, headPC]
  have setup : observations (args false) (remembered headS) = observations (args false) (remembered headT) :=
    args_public false rememberedPC headLiveS headLiveT
  have expandedS : execute keepPointers (enteredCaller s 8#64 4) = remembered headS :=
    remember_effect headS headLiveS
  have expandedT : execute keepPointers (enteredCaller t 8#64 4) = remembered headT :=
    remember_effect headT headLiveT
  simp only [enter, List.append_assoc, observations_append, caller_enter_public 8#64 4 pc sp liveS liveT,
    caller_enter_execution _ _ _ liveS, caller_enter_execution _ _ _ liveT,
    expandedS, expandedT]
  exact congrArg (observations (callerEnter 8#64 4) t ++ ·)
    (congrArg₂ List.append (remember_public headPC headLiveS headLiveT) setup)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : (destination s).base = (destination t).base
  left : (left s).base = (left t).base
  right : (right s).base = (right t).base
  returns : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
theorem public_trace {s t : Cpu} {a b : Authority} {x y : Trace}
    (one : Routes s a x) (other : Routes t b y)
    (sBound : Boundary s) (tBound : Boundary t) (agree : SamePublic s t) :
    x.events = y.events := by
  have sEntry := lower_setup s sBound.live
  have tEntry := lower_setup t tBound.live
  have sLow := lower_effect s sBound
  have tLow := lower_effect t tBound
  have sMiddle := upper_setup s sBound
  have tMiddle := upper_setup t tBound
  have sHigh := upper_effect s sBound
  have tHigh := upper_effect t tBound
  have entry : x.prelude = y.prelude := by
    rw [Replay.observation one.enter (by decide +kernel), Replay.observation other.enter (by decide +kernel)]
    exact prelude_public agree.pc agree.sp sBound.live tBound.live
  have callA : x.lowEvent = y.lowEvent := by
    rw [one.callLow, other.callLow]
    simp only [callEvent, sEntry.pc, tEntry.pc, sEntry.stack, tEntry.stack, agree.pc, agree.sp]
  have leafA : x.lower = y.lower := by
    have otherFirst := other.first
    rw [← show calleeAddr s.rip = calleeAddr t.rip by rw [agree.pc]] at otherFirst
    apply Crypto.BlsFpSub.X86_64.public_trace one.first otherFirst
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [lowCall, called, agree.pc]
      · intro _
        refine ⟨?_, ?_⟩
        · simp only [Crypto.BlsFpSub.X86_64.inputAddr, lowCall, called_reg _ _ _ .rsi (by decide), sEntry.left, tEntry.left, agree.left]
        · simp only [Crypto.BlsFpSub.X86_64.rightAddr, lowCall, called_reg _ _ _ .rdx (by decide), sEntry.right, tEntry.right, agree.right]
      · simp only [Crypto.BlsFpSub.X86_64.resultAddr, lowCall, called_reg _ _ _ .rdi (by decide), sEntry.dst, tEntry.dst, agree.dst]
      · simp only [Crypto.BlsFpSub.X86_64.stackAddr, low_stack _ sBound, low_stack _ tBound, scratchEntry, scratch, agree.sp]
    · rfl
  have setup : x.middle = y.middle := by
    rw [Replay.observation one.prepare (by decide +kernel), Replay.observation other.prepare (by decide +kernel)]
    exact args_public true (by rw [sLow.next, tLow.next, agree.pc]) sLow.live tLow.live
  have callB : x.highEvent = y.highEvent := by
    rw [one.callHigh, other.callHigh]
    simp only [callEvent, sMiddle.pc, tMiddle.pc, sMiddle.stack, tMiddle.stack, agree.pc, agree.sp]
  have leafB : x.upper = y.upper := by
    have otherLast := other.last
    rw [← show calleeAddr s.rip = calleeAddr t.rip by rw [agree.pc]] at otherLast
    apply Crypto.BlsFpSub.X86_64.public_trace one.last otherLast
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [highCall, called, agree.pc]
      · intro _
        refine ⟨?_, ?_⟩
        · simp only [Crypto.BlsFpSub.X86_64.inputAddr, highCall, called_reg _ _ _ .rsi (by decide), sMiddle.left, tMiddle.left, agree.left]
        · simp only [Crypto.BlsFpSub.X86_64.rightAddr, highCall, called_reg _ _ _ .rdx (by decide), sMiddle.right, tMiddle.right, agree.right]
      · simp only [Crypto.BlsFpSub.X86_64.resultAddr, highCall, called_reg _ _ _ .rdi (by decide), sMiddle.dst, tMiddle.dst, agree.dst]
      · simp only [Crypto.BlsFpSub.X86_64.stackAddr, high_stack _ sBound, high_stack _ tBound, scratchEntry, scratch, agree.sp]
    · rfl
  have ending : x.epilogue = y.epilogue := by
    rw [Replay.observation one.leave (by decide +kernel), Replay.observation other.leave (by decide +kernel)]
    exact caller_return_public 8#64 4 (by rw [sHigh.next, tHigh.next, agree.pc])
      (by rw [sHigh.stack, tHigh.stack, agree.sp]) sHigh.live tHigh.live
  simp only [Trace.events, entry, callA, leafA, setup, callB, leafB, ending]

end Crypto.BlsFp2Sub.X86_64
