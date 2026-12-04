import Proofs.BlsFp6MulV.ARMReturn

namespace Crypto.BlsFp6MulV.ARM64

open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation)
open Crypto.Poly1305.ARM64 (callerLeave run_append Replay checkStraightLine checkStraightLine_permitted
  fragment_replay localInstruction routineImage)

def suffix : List Arm64.Instr := highArgs ++ copy ++ middleArgs ++ copy ++ lowArgs ++ copy ++ callerLeave 96

set_option maxRecDepth 12000 in
theorem checked_parts :
    checkStraightLine (routineImage arm64Instructions) 0 prepare = true ∧
    checkStraightLine (routineImage arm64Instructions) 52 suffix = true := by decide +kernel

structure Loaded (base : Word) (s : Arm64.State) : Prop where
  images : ∀ image : Image, (image.program base).CodeLoaded s.mem

structure Trace where
  entry : List InstructionObservation
  child : Crypto.BlsFp2MulNr.ARM64.Trace
  finish : List InstructionObservation

def Trace.events (trace : Trace) (s : Arm64.State) :=
  trace.entry ++ [instructionObservation call (arguments s)] ++ trace.child.events (childEntry s) ++ trace.finish

structure Route (base : Word) (s : Arm64.State) (trace : Trace) : Prop where
  entry : Replay (Image.wrapper.program base) s prepare trace.entry (arguments s)
  child : Child s trace.child
  finish : Replay (Image.wrapper.program base) (afterChild s) suffix trace.finish (complete s)
  rotation : Rotation s
  abi : ABI s
  path : LinkedExecution base s (trace.events s) (complete s)

theorem complete_effect (s : Arm64.State) : runDecoded suffix (afterChild s) = complete s := by
  simp only [suffix, complete, afterCopy, afterMiddle, afterHigh, Phase.run, Phase.setup, run_append]

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

theorem run (s : Arm64.State) (loaded : Loaded s.pc s) (b : Boundary s) :
    ∃ trace, Route s.pc s trace := by
  have pre := prepared_boundary s b
  have wake := pre.live.trans b.status
  have startPC : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  obtain ⟨preSeen, start⟩ := fragment_replay checked_parts.1 startPC (loaded.images .wrapper) wake
  have entry := replay_linked (routine := .wrapper) start (checkStraightLine_permitted checked_parts.1)
  have keep (image : Image) := entry.keeps_code (image.program s.pc) (loaded.images image)
  have callRun := linked_call pre.cursor wake (keep .wrapper)
  have callMem := (child_branch s).mem
  have children : Crypto.BlsFp2MulNr.ARM64.Loaded (s.pc + BitVec.ofInt 64 arm64CalleeDelta) (childEntry s) :=
    ⟨fun image => callMem.symm ▸ keep (.child image)⟩
  obtain ⟨childTrace, child⟩ := child_effect s b pre children
  have childPath := lift_child child.route.path
  have afterLoaded := childPath.keeps_code (Image.wrapper.program s.pc) (callMem.symm ▸ keep .wrapper)
  have rotated := rotation_effect s b child
  have fin := returns s b child rotated
  obtain ⟨endSeen, tail⟩ := fragment_replay checked_parts.2 child.returns afterLoaded ((complete_effect s).symm ▸ fin.running)
  rw [complete_effect] at tail
  have tailPath := replay_linked (routine := .wrapper) tail (checkStraightLine_permitted checked_parts.2)
  exact ⟨⟨preSeen, childTrace, endSeen⟩, start, child, tail, rotated, fin,
    ((entry.append callRun).append childPath).append tailPath⟩

end Crypto.BlsFp6MulV.ARM64
