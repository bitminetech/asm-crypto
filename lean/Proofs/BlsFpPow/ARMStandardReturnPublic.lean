import Proofs.BlsFpPow.ARMStandardReturn
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.ARM64.ImportedTraceRelation

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events restoreCode frameReturnEvents)

private theorem leave_observes {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s) :
    decodedEvents leave s =
      [instructionObservation (addImm .sp .sp 816) s] ++
      frameReturnEvents (s.pc + 4#64) (s.sp + 816#64) 96#64 (c.cpu.readReg64 .lr) := by
  have restore := f.restoration c
  have saved : (release s).mem.read64 ((release s).sp + 8#64) = c.cpu.readReg64 .lr := restore.preserved 1
  rw [leave, decodedEvents_append, release_effect, restore_code_events _ _ restore.aligned restore.readable, saved]
  rw [release_pc, release_sp]
  simp only [decodedEvents]

theorem ReturnArea.paired {base : Word} {c d : Invocation base} {s t : State}
    (left : ReturnArea c s) (right : ReturnArea d t)
    (pcS : s.pc = base + 472#64) (pcT : t.pc = base + 472#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (imageS : (imageAt base .wrapper).CodeLoaded s.mem) (imageT : (imageAt base .wrapper).CodeLoaded t.mem)
    (sp : c.cpu.sp = d.cpu.sp) (link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr) :
    ∃ events, events.length = 8 ∧ LinkedExecution (imageAt base) s events (runDecoded leave s) ∧
      LinkedExecution (imageAt base) t events (runDecoded leave t) := by
  have spNow : s.sp = t.sp := left.stack.trans ((congrArg (· - 912#64) sp).trans right.stack.symm)
  have pc := pcS.trans pcT.symm
  have restoredS := restore_saved c left
  have restoredT := restore_saved d right
  have bytes : Checked 472 leave := by decide +kernel
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment bytes pcS imageS (restoredS.status.trans liveS)
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment bytes pcT imageT (restoredT.status.trans liveT)
  have first : instructionObservation (addImm .sp .sp 816) s = instructionObservation (addImm .sp .sp 816) t :=
    sp_immediate_observation_eq .ADD 816 false s t pc spNow
  have traces : decodedEvents leave s = decodedEvents leave t := by
    rw [leave_observes c left, leave_observes d right, first, pc, spNow, link]
  have eq := replayS.decoded_events.trans (traces.trans replayT.decoded_events.symm)
  exact ⟨_, replayS.event_count, pathS, eq.symm ▸ pathT⟩

end Crypto.BlsFpPow.ARM64.Standard
