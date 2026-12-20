import Proofs.KzgVerifyKzgProof.RISCVDecodeRun
import Proofs.KzgVerifyKzgProof.RISCVWorkerReturn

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

structure Setup (l : Layout) (v : Input) (base : Address) (sc : BorrowScope) (a : CPU) : Prop where
  decoder : Decoder l v base a
  worker : ∀ {s arg}, Launched l v base a s .verify → Decoded v arg →
    Crypto.Kzg.VerifyImpl.RISCV64.Stages.VerifierSite l.worker arg (base + BitVec.ofInt 64 (delta .verify)) sc s

theorem Launched.worker_pair (p : Setup l v base sc a) (q : Setup l v base sc b)
    (h : Launched l v base a s .verify) (g : Launched l v base b t .verify)
    (same : Same a b) :
    ∃ e u z, List.length e ≤ Crypto.Kzg.VerifyImpl.RISCV64.Stages.instructionBound ∧
      Crypto.Kzg.VerifyImpl.RISCV64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) sc s e u ∧ Crypto.Kzg.VerifyImpl.RISCV64.Stages.Journey (base + BitVec.ofInt 64 (delta .verify)) sc t e z ∧
      Closing l v base .accepted a u ∧ Closing l v base .accepted b z := by
  have pa := p.decoder.rights.entry
  have pb := q.decoder.rights.entry
  obtain ⟨arg,left,x⟩ := h.worker_inputs pa
  obtain ⟨arg',right,y⟩ := g.worker_inputs pb
  have eq := left.unique right
  subst arg'
  have u := h.worker_setup pa (p.worker h left) x
  have z := g.worker_setup pb (q.worker g left) y
  have shared : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Same s t := by
    refine ⟨?_⟩
    rw [h.sp,g.sp]
    simp only [stack,Stack.child,Stack.body,same.sp]
  obtain ⟨e,m,n,len,one,two,r,k⟩ := Crypto.Kzg.VerifyImpl.RISCV64.Stages.Setup.serial u z shared
  exact ⟨e,m,n,len,one,two,h.worker_return pa left r,g.worker_return pb left k⟩

#print axioms Launched.worker_pair

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
