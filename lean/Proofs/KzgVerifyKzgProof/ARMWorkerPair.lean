import Proofs.KzgVerifyKzgProof.ARMDecodeRun
import Proofs.KzgVerifyKzgProof.ARMWorkerReturn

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

structure Setup (l : Layout) (v : Input) (base : Address) (fast : Bool) (a : State) : Prop where
  decoder : Decoder l v base fast a
  worker : ∀ {s arg}, Launched l v base fast a s .verify → Decoded v arg →
    Crypto.Kzg.VerifyImpl.ARM64.Stages.VerifierSite l.worker arg (base + BitVec.ofInt 64 (delta .verify)) s

theorem Launched.worker_pair (p : Setup l v base fast a) (q : Setup l v base fast b)
    (h : Launched l v base fast a s .verify) (g : Launched l v base fast b t .verify)
    (same : Same a b) :
    ∃ e u z, List.length e ≤ Crypto.Kzg.VerifyImpl.ARM64.Stages.instructionBound ∧
      Crypto.Kzg.VerifyImpl.ARM64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) s e u ∧ Crypto.Kzg.VerifyImpl.ARM64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) t e z ∧
      Closing l v base fast .accepted a u ∧ Closing l v base fast .accepted b z := by
  have pa := p.decoder.rights.entry
  have pb := q.decoder.rights.entry
  obtain ⟨arg,left,x⟩ := h.worker_inputs pa
  obtain ⟨arg',right,y⟩ := g.worker_inputs pb
  have eq := left.unique right
  subst arg'
  have u := h.worker_setup pa (p.worker h left) x
  have z := g.worker_setup pb (q.worker g left) y
  have shared : Crypto.Kzg.VerifyImpl.ARM64.Stages.Same s t := by
    refine ⟨?_,h.link.trans g.link.symm⟩
    rw [h.sp,g.sp]
    simp only [stack,Stack.child,Stack.body,same.sp]
  obtain ⟨e,m,n,len,one,two,r,k⟩ := Crypto.Kzg.VerifyImpl.ARM64.Stages.Setup.serial fast u z shared
  exact ⟨e,m,n,len,one,two,h.worker_return pa left r,g.worker_return pb left k⟩

#print axioms Launched.worker_pair

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
