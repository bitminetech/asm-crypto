import Proofs.KzgRootsOfUnity.ARMEnter
import Proofs.Poly1305.ARM64MacTraceModel

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Kzg.FrInverse.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState enter_code decodedEvents decodedEvents_append save_code_events)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted Replay.decoded_events)

private def entryTail : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 64 false,
   Crypto.X25519.Mul.ARM64.mov .x19 .x0, Crypto.X25519.Mul.ARM64.mov .x20 .x1]

private theorem entry_tail_events {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents entryTail s = decodedEvents entryTail t := by
  simp only [entryTail, decodedEvents, instructionObservation, dataAccesses]
  congr 2 <;> first | exact pc | exact sp |
    simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Crypto.X25519.Mul.ARM64.mov, pc, sp]

theorem entry_events {s t : State} (a : SaveGrants s) (b : SaveGrants t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents enterCode s = decodedEvents enterCode t := by
  change decodedEvents (saveCode 96#64 ++ entryTail) s = decodedEvents (saveCode 96#64 ++ entryTail) t
  rw [decodedEvents_append, decodedEvents_append,
    save_code_events _ _ a.aligned a.saveAligned a.writes, save_code_events _ _ b.aligned b.saveAligned b.writes,
    enter_code _ _ a.aligned a.saveAligned a.writes, enter_code _ _ b.aligned b.saveAligned b.writes, pc, sp]
  apply congrArg (_ ++ ·)
  apply entry_tail_events
  · change s.pc + 28#64 = t.pc + 28#64
    rw [pc]
  · change s.sp - 96#64 = t.sp - 96#64
    rw [sp]

theorem enter_with_events {base : Word} {s : State} (grants : SaveGrants s) (pc : s.pc = base)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents enterCode s) (enterState s) := by
  have effect := enter_effect s grants
  have running : (runDecoded enterCode s).status = .Running := by rw [effect, enter_state.2.2.2.1, live]
  have pos : s.pc = base + BitVec.ofNat 64 0 := by simpa using pc
  obtain ⟨_, replay⟩ := fragment_replay fragment_starts.1 pos loaded running
  have trace := replay.decoded_events
  rw [trace, effect] at replay
  exact replay_linked (routine := Code.roots) replay (checkStraightLine_permitted fragment_starts.1)

end Crypto.Kzg.RootsOfUnity.ARM64
