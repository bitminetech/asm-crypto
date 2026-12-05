import Proofs.Poly1305.ARM64MacTraceModel
import Proofs.KzgRootsOfUnity.ARMLinked
import Proofs.KzgFrInverse.ARMReturn

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (restoreCode savedRegister decodedEvents decodedEvents_append restore_code_events)
open Crypto.Kzg.FrInverse.ARM64 (Restoration released releaseLocals release_effect restore_effect)
open Crypto.Poly1305.ARM64 (run_append fragment_replay checkStraightLine_permitted)

structure ReturnFacts (base : Word) (entry s out : State) : Prop where
  path : ∃ events, events.length = 8 ∧ LinkedExecution (imageAt base) s events out
  canonical : LinkedExecution (imageAt base) s (decodedEvents finishCode s) out
  pc : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  memory : out.mem = s.mem
  live : out.status = .Running
  regs : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)

theorem finish_path {base : Word} {entry s : State} (ready : Restoration entry (released s))
    (pc : s.pc = base + 0xd0#64) (live : s.status = .Running)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) :
    ReturnFacts base entry s (runDecoded finishCode s) := by
  have entered : runDecoded finishCode s = runDecoded (restoreCode 96#64) (released s) := by
    change runDecoded (releaseLocals ++ restoreCode 96#64) s = _
    rw [run_append, release_effect]
  obtain ⟨ret, sp, mem, status, regs⟩ := restore_effect ready
  have awake : (runDecoded finishCode s).status = .Running := by
    rw [entered, status]
    exact live
  have checked := fragment_starts.2.2.2.2.2.2.2.2.2.2
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded awake
  rw [replay.decoded_events] at replay
  have canonical := replay_linked (imageAt := imageAt base) (routine := Code.roots) replay
    (checkStraightLine_permitted checked)
  refine ⟨⟨_, replay.event_count.trans (by rfl), canonical⟩, canonical, ?_, ?_, ?_, awake, ?_⟩
  · exact congrArg State.pc entered |>.trans ret
  · exact congrArg State.sp entered |>.trans sp
  · exact congrArg State.mem entered |>.trans mem
  · intro i
    exact congrArg (fun state : State => state.readReg64 (savedRegister i.val)) entered |>.trans (regs i)

theorem finish_events {s t first second : State} (left : Restoration first (released s))
    (right : Restoration second (released t)) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (link : first.readReg64 .lr = second.readReg64 .lr) :
    decodedEvents finishCode s = decodedEvents finishCode t := by
  have pcAfter : (released s).pc = (released t).pc := congrArg (· + 4#64) pc
  have spAfter : (released s).sp = (released t).sp := congrArg (· + 64#64) stack
  have firstLink : (released s).mem.read64 ((released s).sp + 8#64) = first.readReg64 .lr := left.preserved 1
  have secondLink : (released t).mem.read64 ((released t).sp + 8#64) = second.readReg64 .lr := right.preserved 1
  have adjustment (u : State) : decodedEvents releaseLocals u =
      [⟨u.pc, u.pc + 4#64, u.sp, u.sp + 64#64, []⟩] := by
    change [instructionObservation (.addSubImm .W64 .ADD .sp .sp 64 false) u] = _
    have oneStep := release_effect u
    change Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD .sp .sp 64 false) u =
      released u at oneStep
    unfold instructionObservation
    rw [oneStep]
    rfl
  change decodedEvents (releaseLocals ++ restoreCode 96#64) s =
    decodedEvents (releaseLocals ++ restoreCode 96#64) t
  rw [decodedEvents_append, decodedEvents_append, release_effect, release_effect, adjustment, adjustment,
    restore_code_events _ _ left.aligned left.readable, restore_code_events _ _ right.aligned right.readable,
    firstLink, secondLink, pc, stack, pcAfter, spAfter, link]

end Crypto.Kzg.RootsOfUnity.ARM64
