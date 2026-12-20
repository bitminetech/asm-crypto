import Proofs.P256Verify.KeyBytes
import Proofs.P256Verify.ARMLoader
import Proofs.P256Verify.ARMLaunch
import Proofs.P256Verify.Stable
import Proofs.P256ECDH.ARMLoadResult
import Proofs.P256PointLoad.ARMEqual

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Baseline (Region)


def keyBuffer (s : State) : Region := ⟨s.readReg64 .x0,65⟩
def initialKey (s : State) := PointLoad.bytesAt s.mem (keyBuffer s).base
def localSP (s : State) := s.sp - 928#64

structure DecodeStart (base : BitVec 64) (s : State) : Prop extends Launch base s where
  space : Space (localSP s) 928
  valid : (keyBuffer s).Valid
  apart : (frame s).Disjoint (keyBuffer s)
  clear : (work (localSP s) 928).Disjoint (keyBuffer s)
  child : ∃ c : PointLoad.ARM64.Resources (liftBase base), c.cpu = liftStart s

attribute [local irreducible] liftStart framed pointed initialKey
variable {base s}

theorem Launch.input (h : Launch base s) : PointLoad.ARM64.inputAt (liftStart s) = keyBuffer s :=
  congrArg (fun p => (⟨p,65⟩ : Region)) ((h.called.saved 0 (by decide)).trans (pointed_effect h.initial).input)

theorem Launch.output (h : Launch base s) :
    PointLoad.ARM64.outputAt (liftStart s) = slotAt (localSP s) 0 96 := by
  have addr := (h.called.saved 1 (by decide)).trans (pointed_effect h.initial).dest
  simp only [PointLoad.ARM64.outputAt,slotAt,localSP,BitVec.add_zero]
  exact congrArg (fun p => (⟨p,96⟩ : Region)) addr

theorem Launch.sp (h : Launch base s) : (liftStart s).sp = localSP s := by
  exact h.called.stack.trans (pointed_effect h.initial).stack

theorem DecodeStart.unchanged (h : DecodeStart base s) :
    Stable (framed s).mem (liftStart s).mem (localSP s) 928 := by
  rw [h.called.memory,(pointed_effect h.initial).memory]
  exact Stable.refl _ _ _

theorem DecodeStart.key (h : DecodeStart base s) :
    PointLoad.bytesAt (liftStart s).mem (PointLoad.ARM64.inputAt (liftStart s)).base = initialKey s := by
  unfold initialKey
  rw [h.input]
  apply input_equal h.valid rfl
  intro p hp
  refine (h.unchanged p (fun hit => h.clear p ⟨hit,hp⟩)).trans ?_
  exact framed_outside h.initial p (fun hit => h.apart p ⟨hit,hp⟩)

end Crypto.P256.Verify.ARM64
