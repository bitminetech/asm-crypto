import Proofs.KzgVerifyKzgProof.Worker
import Proofs.KzgVerifyKzgProof.RISCVWorkerSite
import Proofs.KzgVerifyKzgProof.RISCVInvoke

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {arg : VerifyImpl.Input}

theorem Launched.worker_inputs (p : Entry l v base a) (h : Launched l v base a s .verify) :
    ∃ arg, Decoded v arg ∧ VerifyImpl.Operands l.worker (memory s) arg :=
  Ready.worker h.ready (h.step.trail.data p.inputs p.data.data)

theorem Launched.worker_space (p : Entry l v base a) (h : Launched l v base a s .verify) :
    VerifyImpl.Space l.worker (Crypto.Kzg.VerifyImpl.RISCV64.Stages.stack s) :=
  p.inputs.nested h.step.room h.sp (Nat.le_refl _)

theorem Launched.worker_setup (p : Entry l v base a) (h : Launched l v base a s .verify)
    (site : Crypto.Kzg.VerifyImpl.RISCV64.Stages.VerifierSite l.worker arg (base + BitVec.ofInt 64 (delta .verify)) sc s)
    (data : VerifyImpl.Operands l.worker (memory s) arg) :
    Crypto.Kzg.VerifyImpl.RISCV64.Stages.Setup l.worker arg (base + BitVec.ofInt 64 (delta .verify)) sc s := by
  exact site.setup (h.worker_space p) data
    ⟨h.pc,h.actual.1,h.actual.2.1,h.actual.2.2⟩

#print axioms Launched.worker_inputs
#print axioms Launched.worker_space
#print axioms Launched.worker_setup

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
