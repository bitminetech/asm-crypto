import Proofs.KzgVerifyBlobKzgProof.Worker
import Proofs.KzgVerifyKzgProof.X86WorkerSite
import Proofs.KzgVerifyBlobKzgProof.X86Invoke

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

theorem Launched.worker_inputs (p : Entry l v base hasADX auth a) (h : Launched l v base hasADX a s .verify) :
    ∃ arg, Decoded v arg ∧ VerifyImpl.Operands l.worker (memory s) arg :=
  Ready.worker h.ready (h.step.trail.data p.inputs p.data.data)

theorem Launched.worker_space (p : Entry l v base hasADX auth a) (h : Launched l v base hasADX a s .verify) :
    VerifyImpl.Space l.worker (Crypto.Kzg.VerifyImpl.X86_64.Stages.stack s) :=
  p.inputs.nested h.step.room h.sp (Nat.le_refl _)

theorem Launched.worker_link (p : Entry l v base hasADX auth a)
    (h : Launched l v base hasADX a s .verify)
    (site : Crypto.Kzg.VerifyImpl.X86_64.Stages.VerifierSite l.worker arg (target .verify hasADX base) auth s) :
    Crypto.Kzg.VerifyImpl.X86_64.Stages.Link l.worker s := by
  have outer := p.inputs.outer h.step.room
  have slot : Crypto.Kzg.VerifyImpl.X86_64.Stages.linkSlot s = (stack a).returnSlot := by
    unfold Crypto.Kzg.VerifyImpl.X86_64.Stages.linkSlot
    rw [h.sp];rfl
  have held := Stack.link_in p.inputs.room
  refine ⟨?_,?_,?_,?_,site.canonicalLink⟩
  · rw [slot];exact Stack.link_valid p.inputs.room
  · rw [slot];exact fun x hit => outer.state x ⟨held x hit.2,hit.1⟩
  · rw [slot];exact fun x hit => outer.out x ⟨held x hit.2,hit.1⟩
  · rw [slot,Stack.full]
    have pos : (Crypto.Kzg.VerifyImpl.X86_64.Stages.stack s).sp = (stack a).child := h.sp
    rw [pos]
    exact Stack.child_link p.inputs.room (Nat.le_refl _)

theorem Launched.worker_setup (p : Entry l v base hasADX auth a) (h : Launched l v base hasADX a s .verify)
    (site : Crypto.Kzg.VerifyImpl.X86_64.Stages.VerifierSite l.worker arg (target .verify hasADX base) auth s)
    (data : VerifyImpl.Operands l.worker (memory s) arg) :
    Crypto.Kzg.VerifyImpl.X86_64.Stages.Setup l.worker arg (target .verify hasADX base) auth s := by
  exact site.setup (h.worker_space p) data
    ⟨h.pc,h.actual.1,h.actual.2.1,h.actual.2.2,h.live⟩ (h.worker_link p site)

#print axioms Launched.worker_inputs
#print axioms Launched.worker_space
#print axioms Launched.worker_link
#print axioms Launched.worker_setup

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
