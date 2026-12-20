import Proofs.KzgVerifyImpl.ARMSerial
import Proofs.KzgVerifyKzgProof.Unique
import Proofs.KzgVerifyKzgProof.ARMWorkerCall
import Proofs.KzgVerifyKzgProof.ARMClose

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


variable {arg : VerifyImpl.Input}

theorem Launched.worker_return (p : Entry l v base a)
    (h : Launched l v base fast a s .verify) (decoded : Decoded v arg)
    (r : Crypto.Kzg.VerifyImpl.ARM64.Stages.Outcome l.worker arg fast s t) : Closing l v base fast .accepted a t := by
  have pos : (Crypto.Kzg.VerifyImpl.ARM64.Stages.stack s).sp = (stack a).child := h.sp
  obtain ⟨answer,save⟩ := h.step.trail.checked p.inputs h.step.room decoded pos (Nat.le_refl _) r.effect r.result
  have fixed : BlsCoreVerify.ARM64.Stages.Fixed fast s t :=
    ⟨congrFun r.abi.nonvolatile 0,r.abi.vectors,r.abi.scalar,r.abi.fpsr,r.abi.threadPointer⟩
  refine ⟨r.pc.trans h.link,?_,h.step.saved.trans save,answer,r.live,h.step.fixed.trans fixed⟩
  rw [r.abi.stack,h.sp]
  exact BitVec.sub_zero _

#print axioms Launched.worker_return

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
