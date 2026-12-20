import Proofs.KzgVerifyImpl.X86Serial
import Proofs.KzgVerifyBlobKzgProof.Unique
import Proofs.KzgVerifyBlobKzgProof.X86WorkerCall
import Proofs.KzgVerifyBlobKzgProof.X86Close

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {arg : VerifyImpl.Input}

theorem Launched.worker_return (p : Entry l v base hasADX auth a)
    (h : Launched l v base hasADX a s .verify) (decoded : Decoded v arg)
    (r : Crypto.Kzg.VerifyImpl.X86_64.Stages.Outcome l.worker arg s t) : Closing l v base .accepted a t := by
  have pos : (Crypto.Kzg.VerifyImpl.X86_64.Stages.stack s).sp = (stack a).child := h.sp
  obtain ⟨answer,save⟩ := h.step.trail.checked p.inputs h.step.room decoded pos (Nat.le_refl _) r.effect r.result
  refine ⟨r.abi.pc.trans h.link,?_,h.step.saved.trans save,answer,r.abi.live⟩
  rw [r.abi.stack,h.sp]
  change (stack a).body - 8#64 + 8#64 = _
  bv_omega

#print axioms Launched.worker_return

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
