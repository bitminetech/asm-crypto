import Proofs.BlsFp6Add.X86Run
import Proofs.BlsFp2Add.X86Trace

namespace Crypto.BlsFp6Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses
  caller_enter_public caller_return_public)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp2Add.X86_64 (keepPointers move move_effect lea_reg remembered remember_effect)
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

private theorem args_public (lane : Fin 3) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (args lane) s = observations (args lane) t := by
  fin_cases lane <;>
    simp (config := {decide := true}) [args, argOffset, observations, ctrAccesses, lea_reg, liveS, liveT, pc,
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
  have setup : observations (args 0) (remembered headS) = observations (args 0) (remembered headT) :=
    args_public 0 rememberedPC headLiveS headLiveT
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

private structure PreparedStages (s : Cpu) : Prop where
  lowMem : MemoryProgress s (firstReady s) 0
  middle : Ready s (secondReady s) 1
  midMem : MemoryProgress s (secondReady s) 1
  high : Ready s (thirdReady s) 2
  highMem : MemoryProgress s (thirdReady s) 2
  first : Returned s (firstReturned s) 0
  second : Returned s (secondReturned s) 1
  third : Returned s (thirdReturned s) 2

private theorem prepared (s : Cpu) (b : Boundary s) : PreparedStages s := by
  have initial : MemoryProgress s (firstReady s) 0 :=
    ⟨fun p _ _ => congrArg (fun m : Mem => m.read p) (first_setup s b.live).mem, fun i impossible => by omega⟩
  obtain ⟨one, firstMemory⟩ := advance s (firstReady s) b 0 (first_ready s b.live) initial
  have middle := next_ready s (firstReturned s) 0 1 one (by simp [resume, callOffset, argLength, BitVec.add_assoc])
  have same1 : (firstReturned s).mem = (secondReady s).mem := (args_memory 1 (firstReturned s) one.live).symm
  have midProg := memory_progress_congr same1 firstMemory
  obtain ⟨two, secondMemory⟩ := advance s (secondReady s) b 1 middle midProg
  have upper := next_ready s (secondReturned s) 1 2 two (by simp [resume, callOffset, argLength, BitVec.add_assoc])
  have same2 : (secondReturned s).mem = (thirdReady s).mem := (args_memory 2 (secondReturned s) two.live).symm
  have upperProg := memory_progress_congr same2 secondMemory
  exact ⟨initial, middle, midProg, upper, upperProg, one, two,
    (advance s (thirdReady s) b 2 upper upperProg).1⟩

private theorem child_public {s t u v : Cpu} {lane : Fin 3}
    (same : SamePublic s t) (leftReady : Ready s u lane) (rightReady : Ready t v lane) :
    Crypto.BlsFp2Add.X86_64.SamePublic (called s.rip lane u) (called t.rip lane v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [called, same.pc]
  · simp only [called, Regs.get_set_same, leftReady.stack, rightReady.stack, same.sp]
  · change (called s.rip lane u).regs.get .rdi = (called t.rip lane v).regs.get .rdi
    rw [called_reg s.rip lane u .rdi (by decide), called_reg t.rip lane v .rdi (by decide),
      leftReady.output, rightReady.output]
    exact congrArg (· + argOffset lane) same.dst
  · change (called s.rip lane u).regs.get .rsi = (called t.rip lane v).regs.get .rsi
    rw [called_reg s.rip lane u .rsi (by decide), called_reg t.rip lane v .rsi (by decide),
      leftReady.left, rightReady.left]
    exact congrArg (· + argOffset lane) same.left
  · change (called s.rip lane u).regs.get .rdx = (called t.rip lane v).regs.get .rdx
    rw [called_reg s.rip lane u .rdx (by decide), called_reg t.rip lane v .rdx (by decide),
      leftReady.right, rightReady.right]
    exact congrArg (· + argOffset lane) same.right
  · change (called s.rip lane u).mem.readSize .q ((called s.rip lane u).regs.get .rsp) =
      (called t.rip lane v).mem.readSize .q ((called t.rip lane v).regs.get .rsp)
    rw [called_read_return, called_read_return, same.pc]

private theorem child_trace {s t u v : Cpu} {lane : Fin 3} {a b : Authority} {x y : Crypto.BlsFp2Add.X86_64.Trace}
    (leftBound : Boundary s) (rightBound : Boundary t) (same : SamePublic s t)
    (leftReady : Ready s u lane) (rightReady : Ready t v lane)
    (leftMem : MemoryProgress s u lane.val) (rightMem : MemoryProgress t v lane.val)
    (leftRoute : Crypto.BlsFp2Add.X86_64.Routes (called s.rip lane u) a x)
    (rightRoute : Crypto.BlsFp2Add.X86_64.Routes (called t.rip lane v) b y) : x.events = y.events :=
  Crypto.BlsFp2Add.X86_64.public_trace leftRoute rightRoute
    (entry_facts s u leftBound lane leftReady leftMem).boundary
    (entry_facts t v rightBound lane rightReady rightMem).boundary (child_public same leftReady rightReady)

private theorem call_public {s t u v : Cpu} {lane : Fin 3}
    (same : SamePublic s t) (left : Ready s u lane) (right : Ready t v lane) :
    callEvent (.outer lane) u = callEvent (.outer lane) v := by
  simp only [callEvent, left.pc, right.pc, left.stack, right.stack, same.pc, same.sp]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem public_trace {s t : Cpu} {a b : Authority} {x y : Trace}
    (one : Routes s a x) (other : Routes t b y)
    (leftBound : Boundary s) (rightBound : Boundary t) (same : SamePublic s t) :
    x.events = y.events := by
  have l := prepared s leftBound
  have r := prepared t rightBound
  have low := first_ready s leftBound.live
  have low' := first_ready t rightBound.live
  have prelude : x.start = y.start := by
    rw [Replay.observation one.enter (by decide +kernel), Replay.observation other.enter (by decide +kernel)]
    exact prelude_public same.pc same.sp leftBound.live rightBound.live
  have call0 : x.call0 = y.call0 := by rw [one.lowerCall, other.lowerCall, call_public same low low']
  have stage0 := child_trace leftBound rightBound same low low' l.lowMem r.lowMem one.lower other.lower
  have args1 : x.args1 = y.args1 := by
    rw [Replay.observation one.middleArgs (by decide +kernel), Replay.observation other.middleArgs (by decide +kernel)]
    exact args_public 1 (by rw [l.first.pc, r.first.pc, same.pc]) l.first.live r.first.live
  have call1 : x.call1 = y.call1 := by rw [one.middleCall, other.middleCall, call_public same l.middle r.middle]
  have stage1 := child_trace leftBound rightBound same l.middle r.middle l.midMem r.midMem one.middle other.middle
  have args2 : x.args2 = y.args2 := by
    rw [Replay.observation one.upperArgs (by decide +kernel), Replay.observation other.upperArgs (by decide +kernel)]
    exact args_public 2 (by rw [l.second.pc, r.second.pc, same.pc]) l.second.live r.second.live
  have call2 : x.call2 = y.call2 := by rw [one.upperCall, other.upperCall, call_public same l.high r.high]
  have stage2 := child_trace leftBound rightBound same l.high r.high l.highMem r.highMem one.upper other.upper
  have finish : x.finish = y.finish := by
    rw [Replay.observation one.leave (by decide +kernel), Replay.observation other.leave (by decide +kernel)]
    exact caller_return_public 8#64 4 (by rw [l.third.pc, r.third.pc, same.pc])
      (by rw [l.third.stack, r.third.stack, same.sp]) l.third.live r.third.live
  simp only [Trace.events, prelude, call0, stage0, args1, call1, stage1, args2, call2, stage2, finish]

end Crypto.BlsFp6Add.X86_64
