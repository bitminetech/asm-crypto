import Proofs.KzgVerifyKzgProof.Worker
import Proofs.KzgVerifyKzgProof.ARMWorkerSite
import Proofs.KzgVerifyKzgProof.ARMInvoke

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

theorem Launched.worker_inputs (p : Entry l v base a) (h : Launched l v base fast a s .verify) :
    ∃ arg, Decoded v arg ∧ VerifyImpl.Operands l.worker (memory s) arg :=
  Ready.worker h.ready (h.step.trail.data p.inputs p.data.data)

theorem Launched.worker_space (p : Entry l v base a) (h : Launched l v base fast a s .verify) :
    VerifyImpl.Space l.worker (Crypto.Kzg.VerifyImpl.ARM64.Stages.stack s) :=
  p.inputs.nested h.step.room h.sp (Nat.le_refl _)

theorem Launched.worker_setup (p : Entry l v base a) (h : Launched l v base fast a s .verify)
    (site : Crypto.Kzg.VerifyImpl.ARM64.Stages.VerifierSite l.worker arg (base + BitVec.ofInt 64 (delta .verify)) s)
    (data : VerifyImpl.Operands l.worker (memory s) arg) :
    Crypto.Kzg.VerifyImpl.ARM64.Stages.Setup l.worker arg (base + BitVec.ofInt 64 (delta .verify)) s := by
  exact site.setup (h.worker_space p) data
    ⟨h.pc,h.actual.1,h.actual.2.1,h.actual.2.2,h.live⟩

#print axioms Launched.worker_inputs
#print axioms Launched.worker_space
#print axioms Launched.worker_setup

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
