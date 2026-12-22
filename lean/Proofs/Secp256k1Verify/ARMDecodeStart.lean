import Proofs.Secp256k1Verify.ARMLaunch
import Proofs.Secp256k1Verify.Stable
import Proofs.Secp256k1Decompress.PointView
import Proofs.Secp256k1LiftX.ARMNative

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Baseline (Region)
open Decompress (input_equal)

def keyBuffer (s : State) : Region := ⟨s.readReg64 .x0,33⟩
def initialKey (s : State) := LiftX.bytesAt s.mem (keyBuffer s).base
def localSP (s : State) := s.sp - 928#64

structure DecodeStart (base : BitVec 64) (s : State) : Prop extends Launch base s where
  space : Space (localSP s) 928
  valid : (keyBuffer s).Valid
  apart : (frame s).Disjoint (keyBuffer s)
  clear : (work (localSP s) 928).Disjoint (keyBuffer s)
  child : LiftX.ARM64.Invocation (liftBase base) (liftStart s)

attribute [local irreducible] liftStart framed pointed initialKey
variable {base s}

theorem Launch.input (h : Launch base s) : LiftX.ARM64.inputBuffer (liftStart s) = keyBuffer s :=
  congrArg (fun p => (⟨p,33⟩ : Region)) ((h.called.saved 0 (by decide)).trans (pointed_effect h.initial).input)

theorem Launch.output (h : Launch base s) :
    LiftX.ARM64.outputBuffer (liftStart s) = slotAt (localSP s) 0 96 := by
  have addr := (h.called.saved 1 (by decide)).trans (pointed_effect h.initial).dest
  simp only [LiftX.ARM64.outputBuffer,slotAt,localSP,BitVec.add_zero]
  exact congrArg (fun p => (⟨p,96⟩ : Region)) addr

theorem Launch.sp (h : Launch base s) : (liftStart s).sp = localSP s := by
  exact h.called.stack.trans (pointed_effect h.initial).stack

theorem DecodeStart.unchanged (h : DecodeStart base s) :
    Stable (framed s).mem (liftStart s).mem (localSP s) 928 := by
  rw [h.called.memory,(pointed_effect h.initial).memory]
  exact Stable.refl _ _ _

theorem DecodeStart.key (h : DecodeStart base s) :
    LiftX.ARM64.inputBytes (liftStart s) = initialKey s := by
  unfold LiftX.ARM64.inputBytes initialKey
  rw [h.input]
  apply input_equal h.valid rfl
  intro p hp
  refine (h.unchanged p (fun hit => h.clear p ⟨hit,hp⟩)).trans ?_
  exact framed_outside h.initial p (fun hit => h.apart p ⟨hit,hp⟩)

theorem DecodeStart.public {t} (h : DecodeStart base s) (g : DecodeStart base t)
    (stack : s.sp = t.sp) (input : s.readReg64 .x0 = t.readReg64 .x0)
    (same : initialKey s = initialKey t) : LiftX.ARM64.SamePublic (liftStart s) (liftStart t) := by
  have sp : localSP s = localSP t := by rw [localSP,localSP,stack]
  refine ⟨?_,?_,?_,h.key.trans (same.trans g.key.symm),h.called.link.trans g.called.link.symm⟩
  · rw [h.sp,g.sp,sp]
  · rw [h.input,g.input]; exact input
  · rw [h.output,g.output,sp]

end Crypto.Secp256k1.Verify.ARM64
