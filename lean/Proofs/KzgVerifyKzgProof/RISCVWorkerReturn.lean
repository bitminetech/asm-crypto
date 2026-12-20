import Proofs.KzgVerifyImpl.RISCVSerial
import Proofs.KzgVerifyKzgProof.Unique
import Proofs.KzgVerifyKzgProof.RISCVWorkerCall
import Proofs.KzgVerifyKzgProof.RISCVClose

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

theorem Launched.worker_return (p : Entry l v base a)
    (h : Launched l v base a s .verify) (decoded : Decoded v arg)
    (r : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Outcome l.worker arg s t) : Closing l v base .accepted a t := by
  have pos : (Crypto.Kzg.VerifyImpl.RISCV64.Stages.stack s).sp = (stack a).child := h.sp
  obtain ⟨answer,save⟩ := h.step.trail.checked p.inputs h.step.room decoded pos (Nat.le_refl _) r.effect r.result
  refine ⟨r.pc.trans h.link,?_,h.step.saved.trans save,answer,h.step.fixed.trans r.abi.toPlain⟩
  rw [r.abi.stack,h.sp]
  exact BitVec.sub_zero _

#print axioms Launched.worker_return

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
