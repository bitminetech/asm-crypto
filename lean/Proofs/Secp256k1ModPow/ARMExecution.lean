import Proofs.Secp256k1ModPow.ARMReturn
import Proofs.Secp256k1ModPow.ARMLoopReplay

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

namespace Invocation

variable {base : Word} (c : Invocation base)

def trace : List InstructionObservation :=
  (decodedEvents enter c.cpu ++ loopTrace 256 c.loopStart) ++ decodedEvents leave c.loopEnd

theorem start_status : c.loopStart.status = .Running :=
  c.initialized.initialized.status.trans (c.open_frame.status.trans c.alive)

theorem returned_status : c.returned.status = .Running := c.exit_effect.status.trans c.loop_status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
theorem execution : LinkedExecution (imageAt base) c.cpu c.trace c.returned := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have ready : (runDecoded enter c.cpu).status = .Running := c.entered_exact ▸ c.start_status
  obtain ⟨first, opening⟩ := fragment_replay entry_checked pc c.code ready
  have before := replay_linked (imageAt := imageAt base) (routine := .exponentiate) opening
    (checkStraightLine_permitted entry_checked)
  rw [opening.decoded_events, c.entered_exact] at before
  have main : LinkedExecution (imageAt base) c.loopStart (loopTrace 256 c.loopStart) c.loopEnd :=
    loop_replay 256 c.loopStart (by decide) c.initialized.ready c.loop_begin_pc c.initialized.initialized.index
      c.start_status (before.keeps_code c.code) (before.keeps_code c.child)
  have firstPart := before.append main
  obtain ⟨last, finish⟩ := fragment_replay exit_checked c.loop_end_pc (firstPart.keeps_code c.code) c.returned_status
  have after := replay_linked (imageAt := imageAt base) (routine := .exponentiate) finish
    (checkStraightLine_permitted exit_checked)
  rw [finish.decoded_events] at after
  exact firstPart.append after

theorem trace_bound : c.trace.length ≤ 120359 := by
  have loop := loopTrace_bound 256 c.loopStart
  have head : enter.length = 24 := by decide +kernel
  have tail : leave.length = 15 := by decide +kernel
  simp only [trace, List.length_append, decodedEvents_length, head, tail]
  omega

end Invocation

end Crypto.Secp256k1.ModPow.ARM64
