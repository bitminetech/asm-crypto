import Proofs.BlsFp6NegStandard.X86Grants
import Proofs.BlsFp6NegStandard.X86Return
import Proofs.BlsFp2NegStandard.X86Run

namespace Crypto.BlsFp6NegStandard.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (Replay fragment_replay checkFragment DataGrants)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)

local notation "F2" => Crypto.BlsFp2NegStandard.X86_64.fullRun
local notation "Fp2Trace" => Crypto.BlsFp2NegStandard.X86_64.Trace
local notation "Fp2Routes" => Crypto.BlsFp2NegStandard.X86_64.Routes

structure Trace where
  start : List Event
  call0 : Event
  child0 : Fp2Trace
  args1 : List Event
  call1 : Event
  child1 : Fp2Trace
  args2 : List Event
  call2 : Event
  child2 : Fp2Trace
  finish : List Event

def Trace.events (t : Trace) : List Event :=
  t.start ++ [t.call0] ++ t.child0.events ++ t.args1 ++ [t.call1] ++ t.child1.events ++
    t.args2 ++ [t.call2] ++ t.child2.events ++ t.finish

structure Routes (s : Cpu) (a : Authority) (t : Trace) : Prop where
  enter : Replay x86Instructions s.rip a s enter t.start (firstReady s)
  lowerCall : t.call0 = callEvent (.outer 0) (firstReady s)
  lower : Fp2Routes (firstEntry s) a t.child0
  middleArgs : Replay x86Instructions s.rip a (firstReturned s) (args 1) t.args1 (secondReady s)
  middleCall : t.call1 = callEvent (.outer 1) (secondReady s)
  middle : Fp2Routes (secondEntry s) a t.child1
  upperArgs : Replay x86Instructions s.rip a (secondReturned s) (args 2) t.args2 (thirdReady s)
  upperCall : t.call2 = callEvent (.outer 2) (thirdReady s)
  upper : Fp2Routes (thirdEntry s) a t.child2
  leave : Replay x86Instructions s.rip a (thirdReturned s) (returnCode 8#64 4) t.finish (fullRun s)

set_option maxRecDepth 12000 in
private theorem fragments :
    checkFragment x86Instructions 0 enter = true ∧
    checkFragment x86Instructions 32 (args 1) = true ∧
    checkFragment x86Instructions 45 (args 2) = true ∧
    checkFragment x86Instructions 64 (returnCode 8#64 4) = true := by
  decide +kernel

private def wrapperShape (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_replay {s t : Cpu} {ops : List Instr} {events : List Event}
    {base : Val} {a : Authority} (h : Replay x86Instructions base a s ops events t)
    (checked : ops.all wrapperShape = true) :
    Crypto.X86_64.FieldReplay.Replay Image.wrapper.decoder x86Instructions base a s ops events t := by
  induction h with
  | nil => exact .nil _
  | @step s t i tail events data live fetch form observe grants _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have access : Crypto.BlsFpNeg.X86_64.localAccesses s i =
        Crypto.P256.ModAdd.X86_64.dataAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at checked
      all_goals rfl
    have localForm : Crypto.BlsFpNeg.X86_64.LocalForm i := by
      cases form with
      | scalar scalar => exact .scalar scalar
      | select _ _ _ _ _ same => simp [same, wrapperShape] at checked
      | selectRegister _ _ _ _ same => simp [same, wrapperShape] at checked
    exact .step live fetch localForm (access.trans observe) grants (ih checked.2)

private theorem wrapper_fragment {start curr next : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (mapped : Placed start curr a) (checked : checkFragment x86Instructions off ops = true)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 off) (allowed : DataGrants a ops curr)
    (scalar : ops.all wrapperShape = true) (value : execute ops curr = next) (live : next.ms = none) :
    ∃ events, Replay x86Instructions start.rip a curr ops events next ∧ Path start a curr events next := by
  obtain ⟨events, segment⟩ := fragment_replay (s := curr) checked pc (mapped.image .wrapper)
    (mapped.code .wrapper) allowed (value.symm ▸ live)
  rw [value] at segment
  refine ⟨events, segment, ?_⟩
  rw [← List.append_nil events]
  exact .segment .wrapper (wrapper_replay segment scalar) (.nil _)

private theorem outer_call {s curr : Cpu} {a : Authority} {lane : Fin 3}
    (ready : Ready s curr lane) (b : Boundary s) (mapped : Placed s curr a) (allowed : Grants s a) :
    Path s a curr [callEvent (.outer lane) curr] (called s.rip lane curr) :=
  .call (.outer lane) ready.live
    (fetch_loaded (mapped.image .wrapper) ready.pc (call_cert (.outer lane)).2 (call_cert (.outer lane)).1)
    ready.pc b.target (call_grants b allowed mapped lane ready.pc ready.stack) (.nil _)

private theorem child_fragment {s curr : Cpu} {a : Authority} {lane : Fin 3}
    (ready : Ready s curr lane) (b : Boundary s) (input : MemoryProgress s curr lane.val)
    (mapped : Placed s (called s.rip lane curr) a) (allowed : Grants s a) :
    ∃ t, Fp2Routes (called s.rip lane curr) a t ∧
      Path s a (called s.rip lane curr) t.events (F2 (called s.rip lane curr)) := by
  let child := called s.rip lane curr
  have atChild : child.rip = calleeAddr s.rip := rfl
  have nested := entry_facts s curr b lane ready input
  obtain ⟨t, trace, path⟩ := Crypto.BlsFp2NegStandard.X86_64.run nested.boundary
    (mapped.for_child atChild) (child_grants b allowed lane ready)
  exact ⟨t, trace, Path.child atChild path⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 9000000 in
theorem run (s : Cpu) (b : Boundary s) {a : Authority} (mapped : Placed s s a) (allowed : Grants s a) :
    ∃ t, Routes s a t ∧ Path s a s t.events (fullRun s) := by
  have lower := first_setup s b.live
  have initialMem : MemoryProgress s (firstReady s) 0 :=
    ⟨fun p _ _ => congrArg (fun m : Mem => m.read p) lower.mem, fun i impossible => by omega⟩
  have initialPC : s.rip = s.rip + BitVec.ofNat 64 0 := by simp
  obtain ⟨e0, r0, start⟩ := wrapper_fragment mapped fragments.1 initialPC
    (enter_grants s b a allowed) (by decide +kernel) (show execute enter s = firstReady s from rfl) lower.live
  have low := first_ready s b.live
  have jump0 := outer_call low b (start.keeps_placed mapped) allowed
  have start0 := start.append jump0
  obtain ⟨t0, inner0, traced0⟩ := child_fragment low b initialMem (start0.keeps_placed mapped) allowed
  have end0 := start0.append traced0
  obtain ⟨ret0, mem0⟩ := advance s (firstReady s) b 0 low initialMem
  have middle := next_ready s (firstReturned s) 0 1 ret0 (by simp [resume, callOffset, argLength, BitVec.add_assoc])
  obtain ⟨e1, r1, setup1⟩ := wrapper_fragment (end0.keeps_placed mapped) fragments.2.1 ret0.pc
    (argument_grants a (firstReturned s) 1) (by decide +kernel) (show execute (args 1) (firstReturned s) = secondReady s from rfl) middle.live
  have through1 := end0.append setup1
  have jump1 := outer_call middle b (through1.keeps_placed mapped) allowed
  have start1 := through1.append jump1
  have middleMem : (firstReturned s).mem = (secondReady s).mem :=
    (args_memory 1 (firstReturned s) ret0.live).symm
  have input1 := memory_progress_congr middleMem mem0
  obtain ⟨t1, inner1, traced1⟩ := child_fragment middle b input1 (start1.keeps_placed mapped) allowed
  have end1 := start1.append traced1
  obtain ⟨ret1, mem1⟩ := advance s (secondReady s) b 1 middle input1
  have high := next_ready s (secondReturned s) 1 2 ret1 (by simp [resume, callOffset, argLength, BitVec.add_assoc])
  obtain ⟨e2, r2, setup2⟩ := wrapper_fragment (end1.keeps_placed mapped) fragments.2.2.1 ret1.pc
    (argument_grants a (secondReturned s) 2) (by decide +kernel) (show execute (args 2) (secondReturned s) = thirdReady s from rfl) high.live
  have through2 := end1.append setup2
  have jump2 := outer_call high b (through2.keeps_placed mapped) allowed
  have start2 := through2.append jump2
  have upperMem : (secondReturned s).mem = (thirdReady s).mem :=
    (args_memory 2 (secondReturned s) ret1.live).symm
  have input2 := memory_progress_congr upperMem mem1
  obtain ⟨t2, inner2, traced2⟩ := child_fragment high b input2 (start2.keeps_placed mapped) allowed
  have end2 := start2.append traced2
  obtain ⟨ret2, _⟩ := advance s (thirdReady s) b 2 high input2
  have final := serial s b
  obtain ⟨ex, rx, ending⟩ := wrapper_fragment (end2.keeps_placed mapped) fragments.2.2.2 ret2.pc
    (leave_grants s b a allowed) (by decide +kernel) (show execute (returnCode 8#64 4) (thirdReturned s) = fullRun s from rfl) final.live
  refine ⟨⟨e0, callEvent (.outer 0) (firstReady s), t0, e1, callEvent (.outer 1) (secondReady s), t1,
    e2, callEvent (.outer 2) (thirdReady s), t2, ex⟩,
    ⟨r0, rfl, inner0, r1, rfl, inner1, r2, rfl, inner2, rx⟩, ?_⟩
  simpa only [Trace.events, List.append_assoc] using end2.append ending

theorem Routes.count {s : Cpu} {a : Authority} {t : Trace} (r : Routes s a t) : t.events.length = 317 := by
  simp only [Trace.events, List.length_append, List.length_singleton, r.enter.event_count,
    r.lower.count, r.middleArgs.event_count, r.middle.count, r.upperArgs.event_count,
    r.upper.count, r.leave.event_count]
  decide +kernel

end Crypto.BlsFp6NegStandard.X86_64
