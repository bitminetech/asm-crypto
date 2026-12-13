import Proofs.BlsFp6SubStandard.X86Advance

namespace Crypto.BlsFp6SubStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.BlsFp2SubStandard.X86_64 (entered enter leave returned)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure Run {sha : Bool} {base : Val} (c : Call sha base) where
  front : List Event
  low : Stage c 0 (invoked sha base 0 (entered c.cpu))
  cross1 : List Event
  mid : Stage c 1 (invoked sha base 1 (argState 1 low.out))
  cross2 : List Event
  high : Stage c 2 (invoked sha base 2 (argState 2 mid.out))
  tail : List Event
  lowReady : Ready c 0 (invoked sha base 0 (entered c.cpu))
  midReady : Ready c 1 (invoked sha base 1 (argState 1 low.out))
  highReady : Ready c 2 (invoked sha base 2 (argState 2 mid.out))
  entryReplay : Replay (bytes sha) base (clipped c) c.cpu enter front (entered c.cpu)
  midReplay : Replay (bytes sha) base (clipped c) low.out (args 96 4) cross1 (argState 1 low.out)
  highReplay : Replay (bytes sha) base (clipped c) mid.out (args 192 7) cross2 (argState 2 mid.out)
  exitReplay : Replay (bytes sha) base (clipped c) high.out leave tail (returned high.out)
  lowInput : ∃ events, ∃ path : LinkedReplay (family sha base) (clipped c) c.cpu events
    (invoked sha base 0 (entered c.cpu)), low.input = child_call path lowReady
  midInput : ∃ events, ∃ path : LinkedReplay (family sha base) (clipped c) c.cpu events
    (invoked sha base 1 (argState 1 low.out)), mid.input = child_call path midReady
  highInput : ∃ events, ∃ path : LinkedReplay (family sha base) (clipped c) c.cpu events
    (invoked sha base 2 (argState 2 mid.out)), high.input = child_call path highReady

def Run.trace {sha : Bool} {base : Val} {c : Call sha base} (r : Run c) : List Event :=
  r.front ++ [callEvent sha 13 (entered c.cpu)] ++ r.low.events ++
    r.cross1 ++ [callEvent sha 31 (argState 1 r.low.out)] ++ r.mid.events ++
    r.cross2 ++ [callEvent sha 58 (argState 2 r.mid.out)] ++ r.high.events ++ r.tail

theorem run {sha : Bool} {base : Val} (c : Call sha base) :
    ∃ r : Run c, LinkedReplay (family sha base) (clipped c) c.cpu r.trace (returned r.high.out) := by
  obtain ⟨front, frontReplay, entry⟩ := entry_segment c
  have p0 := entered_position c
  have ready0 := invoke_ready p0
  have before0 := entry.append (invoke_path entry p0)
  obtain ⟨low, input0⟩ := make_stage before0 ready0
  have after0 := before0.append low.path
  obtain ⟨pc0, sp0, live0⟩ := low.position ready0
  obtain ⟨cross1, crossReplay1, next1⟩ := cross_segment 1 (by decide) after0 pc0 live0
  have regs0 := low.pointers (invoke_pointers sha base 0 (entered_pointers c.cpu))
  have p1 := cross_position 1 (by decide) pc0 sp0 live0 regs0
  have ready1 := invoke_ready p1
  have preCall1 := after0.append next1
  have before1 := preCall1.append (invoke_path preCall1 p1)
  obtain ⟨mid, input1⟩ := make_stage before1 ready1
  have after1 := before1.append mid.path
  obtain ⟨pc1, sp1, live1⟩ := mid.position ready1
  obtain ⟨cross2, crossReplay2, next2⟩ := cross_segment 2 (by decide) after1 pc1 live1
  have regs1 := mid.pointers (invoke_pointers sha base 1 (args_pointers 1 regs0))
  have p2 := cross_position 2 (by decide) pc1 sp1 live1 regs1
  have ready2 := invoke_ready p2
  have preCall2 := after1.append next2
  have before2 := preCall2.append (invoke_path preCall2 p2)
  obtain ⟨high, input2⟩ := make_stage before2 ready2
  have after2 := before2.append high.path
  obtain ⟨pc2, sp2, live2⟩ := high.position ready2
  obtain ⟨tail, rest, done⟩ := tail_segment c after2 pc2 sp2 live2
  refine ⟨⟨front, low, cross1, mid, cross2, high, tail, ready0, ready1, ready2,
    frontReplay, crossReplay1, crossReplay2, rest,
    ⟨_,before0,input0⟩, ⟨_,before1,input1⟩, ⟨_,before2,input2⟩⟩, ?_⟩
  exact after2.append done

def stepCount : Nat := enter.length + (args 96 4).length + (args 192 7).length + leave.length +
  3 * (1 + Crypto.BlsFp2SubStandard.X86_64.stepCount)

private theorem replay_length {code : List (Array UInt8)} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (r : Replay code base a s ops events t) :
    events.length = ops.length := by
  induction r <;> simp_all

theorem Run.count {sha : Bool} {base : Val} {c : Call sha base} (r : Run c) :
    r.trace.length = stepCount := by
  simp only [Run.trace, stepCount, List.length_append, List.length_singleton, replay_length r.entryReplay,
    replay_length r.midReplay, replay_length r.highReplay, replay_length r.exitReplay,
    Stage.events, r.low.run.event_count, r.mid.run.event_count, r.high.run.event_count]
  omega

end Crypto.BlsFp6SubStandard.X86_64
