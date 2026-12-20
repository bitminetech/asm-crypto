import Proofs.KzgVerifyBlobKzgProof.RISCVPlan

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : CPU}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

variable {img : Crypto.Kzg.Challenge.RISCV64.Image}
inductive Evaluating (base : Address) : CPU → (List (List Access)) → CPU → Prop where
  | pass {t e} (c : Crypto.Kzg.Evaluate.RISCV64.Caller (base + BitVec.ofInt 64 (Wrapper.Follow.delta .evaluate)))
      (r : Crypto.Kzg.Evaluate.RISCV64.BlobRun c t e) : Evaluating base c.cpu e t

theorem CalcLaunch.eval_run (p : Plan img l v base sc a) (q : Plan img l v base sc b) (same : Same a b)
    (h : CalcLaunch l v base a s .evaluate) (g : CalcLaunch l v base b t .evaluate) :
    ∃ e u z, List.length e ≤ evalLimit ∧ Evaluating base s e u ∧ Evaluating base t e z ∧
      Before l v base a u .proof ∧ Before l v base b z .proof := by
  obtain ⟨_,left⟩ := p.evaluate h
  obtain ⟨_,right⟩ := q.evaluate g
  obtain ⟨u,z,e,r,w,len⟩ := eval_pair p.entry h left p.aligned q.entry g right q.aligned same
  exact ⟨e,u,z,len,.pass (evalCall p.entry h left p.aligned) r,
    .pass (evalCall q.entry g right q.aligned) w,
    eval_back p.entry h left p.aligned r,eval_back q.entry g right q.aligned w⟩

#print axioms CalcLaunch.eval_run

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
