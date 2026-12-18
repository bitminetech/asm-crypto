import Proofs.BlsHashToG2Point.ARMStep

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

def reset (s : Arm64.State) := (s.writeReg64 .x0 0#64).advancePC
def resetEvents (base top : BitVec 64) : List InstructionObservation :=
  [⟨base + 216#64,base + 216#64 + 4#64,top,top,[]⟩]

variable {l : Layout} {base top : BitVec 64} {a s t u v : Arm64.State} {i : Phase} {e f : List InstructionObservation} {active : 0 < i.remaining} {b : Arm64.State}

theorem reset_replay (g : Supply l base top a) (h : Cursor l base top a .success s) :
    Path l base top s (resetEvents base top) (reset s) := by
  have x := g.ready h.frame h.live
  have pc : s.pc = base + 216#64 := h.pc
  apply Path.wrapper x

  have checked := Wrapper.status_checked
  have live : (runDecoded [statusCode] s).status = .Running := by
    rw [status_written]
    exact h.live
  obtain ⟨ev,run⟩ := fragment_replay checked pc x.loaded live
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted checked)
  rw [replay_observes run,status_written] at path
  change LinkedExecution (imageAt base) s [Crypto.ARM64.Imported.instructionObservation statusCode s] (reset s) at path
  rw [status_event,pc,h.stack] at path
  exact path

#print axioms reset_replay

end Crypto.BlsHashToG2Point.ARM64.Stages
