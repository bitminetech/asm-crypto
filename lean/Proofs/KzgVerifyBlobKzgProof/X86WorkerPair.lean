import Proofs.KzgVerifyBlobKzgProof.X86DecodeRun
import Proofs.KzgVerifyBlobKzgProof.X86WorkerReturn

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

structure Setup (l : Layout) (v : Input) (base : Address) (auth : Authority) (a : Cpu) : Prop where
  decoder : Decoder l v base hasADX auth a
  worker : ∀ {s arg}, Launched l v base hasADX a s .verify → Decoded v arg →
    Crypto.Kzg.VerifyImpl.X86_64.Stages.VerifierSite l.worker arg (target .verify hasADX base) auth s

theorem Launched.worker_pair (p : Setup l v base auth a) (q : Setup l v base auth b)
    (h : Launched l v base hasADX a s .verify) (g : Launched l v base hasADX b t .verify)
    (same : Same a b) :
    ∃ e u z, List.length e ≤ Crypto.Kzg.VerifyImpl.X86_64.Stages.instructionBound ∧
      Crypto.Kzg.VerifyImpl.X86_64.Stages.Journey (target .verify hasADX base) auth s e u ∧ Crypto.Kzg.VerifyImpl.X86_64.Stages.Journey (target .verify hasADX base) auth t e z ∧
      Closing l v base .accepted a u ∧ Closing l v base .accepted b z := by
  have pa := p.decoder.rights.entry
  have pb := q.decoder.rights.entry
  obtain ⟨arg,left,x⟩ := h.worker_inputs pa
  obtain ⟨arg',right,y⟩ := g.worker_inputs pb
  have eq := left.unique right
  subst arg'
  have u := h.worker_setup pa (p.worker h left) x
  have z := g.worker_setup pb (q.worker g left) y
  have shared : Crypto.Kzg.VerifyImpl.X86_64.Stages.Same s t := by
    refine ⟨?_⟩
    rw [h.sp,g.sp]
    simp only [stack,Stack.child,Stack.body,same.sp]
  obtain ⟨e,m,n,len,one,two,r,k⟩ := Crypto.Kzg.VerifyImpl.X86_64.Stages.Setup.serial u z shared
  exact ⟨e,m,n,len,one,two,h.worker_return pa left r,g.worker_return pb left k⟩

#print axioms Launched.worker_pair

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
