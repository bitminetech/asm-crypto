import Proofs.BlsFp6AddStandard.ARMAdvance

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp6AddStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.BlsFp2AddStandard.ARM64 (entered savedMemory returned leave_effect)

structure Stage {base : Word} (c : Call base) (i : Fin 3) (s : State) where
  ready : Ready c i s
  reads : ∀ p, (lowerFrame c.cpu).Contains p → s.mem.canRead p 1 = true
  route : Crypto.BlsFp2AddStandard.ARM64.Routes (childCall ready reads)
  out : State
  path : Path base s route.observations out
  effect : ChildEffect c i s out

theorem stage_exists {base : Word} {c : Call base} {i s} (ready : Ready c i s)
    (reads : ∀ p, (lowerFrame c.cpu).Contains p → s.mem.canRead p 1 = true) :
    Nonempty (Stage c i s) := by
  obtain ⟨route, out, path, effect⟩ := child_stage ready reads
  exact ⟨⟨ready, reads, route, out, path, effect⟩⟩

theorem start_reads {base : Word} (c : Call base) (p : Word) :
    c.cpu.mem.canRead p 1 = true → (start base c.cpu).mem.canRead p 1 = true := by
  change _ → (savedMemory c.cpu).canRead p 1 = true
  intro h
  exact writeWords_canRead _ _ _ _ _ _ h

theorem exit_path {base : Word} (c : Call base) {s : State}
    (pc : s.pc = base + 64#64) (sp : s.sp = c.cpu.sp - 48#64)
    (live : s.status = .Running) (loaded : (wrapper base).CodeLoaded s.mem)
    (reads : ∀ p, (upperFrame c.cpu).Contains p → s.mem.canRead p 1 = true) :
    ∃ e, Replay (wrapper base) s leave e (returned s) ∧ Path base s e (returned s) := by
  have aligned : s.spAligned = true := by
    unfold State.spAligned
    rw [sp]
    exact beq_iff_eq.mpr (outer_aligned c)
  have access (i : Fin 6) : s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have h := caller_region_read _ _ (upper_valid c.stackExtent) reads (8 * i.val) 8
      (by change _ ≤ 48; have := i.isLt; omega)
    rw [sp]
    rwa [outer_frame] at h
  have step : runDecoded leave s = returned s := leave_effect s aligned access
  obtain ⟨events, replay, path⟩ := wrapper_path checked_fragments.2.2.2.2.2.2 pc loaded
    ((congrArg State.status step).trans live)
  rw [step] at replay path
  exact ⟨events, replay, path⟩

structure Run {base : Word} (c : Call base) where
  prologue : List InstructionObservation
  low : Stage c 0 (start base c.cpu)
  cross1 : List InstructionObservation
  mid : Stage c 1 (next base 1 low.out)
  cross2 : List InstructionObservation
  high : Stage c 2 (next base 2 mid.out)
  epilogue : List InstructionObservation
  entryReplay : Replay (wrapper base) c.cpu enter prologue (entered c.cpu)
  midReplay : Replay (wrapper base) low.out (args 96) cross1 (midState 1 low.out)
  highReplay : Replay (wrapper base) mid.out (args 192) cross2 (midState 2 mid.out)
  exitReplay : Replay (wrapper base) high.out leave epilogue (returned high.out)

def Run.trace {base : Word} {c : Call base} (run : Run c) : List InstructionObservation :=
  run.prologue ++ [instructionObservation (branch 28) (entered c.cpu)] ++ run.low.route.observations ++
    run.cross1 ++ [instructionObservation (branch 44) (midState 1 run.low.out)] ++ run.mid.route.observations ++
    run.cross2 ++ [instructionObservation (branch 60) (midState 2 run.mid.out)] ++ run.high.route.observations ++ run.epilogue

def stepCount : Nat := enter.length + 3 * (1 + Crypto.BlsFp2AddStandard.ARM64.stepCount) +
  (args 96).length + (args 192).length + leave.length

theorem Run.count {base : Word} {c : Call base} (r : Run c) : r.trace.length = stepCount := by
  simp only [Run.trace, List.length_append, List.length_singleton, r.entryReplay.event_count,
    r.low.route.count, r.midReplay.event_count, r.mid.route.count, r.highReplay.event_count,
    r.high.route.count, r.exitReplay.event_count, stepCount, Crypto.BlsFp2AddStandard.ARM64.stepCount]
  omega

theorem run {base : Word} (c : Call base) :
    ∃ r : Run c, Path base c.cpu r.trace (returned r.high.out) := by
  obtain ⟨events, entryReplay, entry⟩ := outer_entry c
  obtain ⟨lo⟩ := stage_exists (first_ready c entry) (fun p hp =>
    start_reads c p (c.readFrame p (lower_member c.stackExtent hp)))
  have path1 := entry.append lo.path
  have pc1 := lo.effect.pc.trans (invoke_link base 28 (entered c.cpu))
  obtain ⟨ev1, replay1, prep1⟩ := next_stage (c := c) (i := 1) (by decide) pc1 lo.effect.live
    (path1.keeps_code c.wrapperLoaded)
  let ready1 := next_ready (c := c) (i := 1) (by decide) lo.effect.live
    (lo.effect.sp.trans lo.ready.sp) (child_pointers (start_pointers base c.cpu) lo.effect)
    (child_inputs lo.ready lo.effect lo.path) (path1.keeps_code c.childLoaded) (path1.keeps_code c.scalarLoaded)
  obtain ⟨mid⟩ := stage_exists ready1 (fun p hp => lo.effect.read p (lo.reads p hp))
  have path2 := (path1.append prep1).append mid.path
  have pc2 := mid.effect.pc.trans (invoke_link base 44 (midState 1 lo.out))
  obtain ⟨ev2, replay2, prep2⟩ := next_stage (c := c) (i := 2) (by decide) pc2 mid.effect.live
    (path2.keeps_code c.wrapperLoaded)
  let ready2 := next_ready (c := c) (i := 2) (by decide) mid.effect.live
    (mid.effect.sp.trans mid.ready.sp)
    (child_pointers (next_pointers base 1 (child_pointers (start_pointers base c.cpu) lo.effect)) mid.effect)
    (child_inputs mid.ready mid.effect mid.path) (path2.keeps_code c.childLoaded) (path2.keeps_code c.scalarLoaded)
  obtain ⟨hi⟩ := stage_exists ready2 (fun p hp => mid.effect.read p (mid.reads p hp))
  have path3 := (path2.append prep2).append hi.path
  have pc3 := hi.effect.pc.trans (invoke_link base 60 (midState 2 mid.out))
  obtain ⟨tail, tailReplay, finish⟩ := exit_path c pc3 (hi.effect.sp.trans hi.ready.sp) hi.effect.live
    (path3.keeps_code c.wrapperLoaded) (fun p hp => hi.effect.read p (mid.effect.read p (lo.effect.read p
      (start_reads c p (c.readFrame p (upper_member c.stackExtent hp))))))
  refine ⟨⟨events, lo, ev1, mid, ev2, hi, tail, entryReplay, replay1, replay2, tailReplay⟩, ?_⟩
  simpa [Run.trace, path3, path2, path1, List.append_assoc] using path3.append finish

end Crypto.BlsFp6AddStandard.ARM64
