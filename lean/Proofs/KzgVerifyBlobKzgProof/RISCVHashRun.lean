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
inductive Hashing (base : Address) : CPU → (List (List Access)) → CPU → Prop where
  | pass {s t e} (path : Crypto.Kzg.Challenge.RISCV64.SerialPath s e t) : Hashing base s e t

theorem CalcLaunch.hash_run (p : Plan img l v base sc a) (q : Plan img l v base sc b) (same : Same a b)
    (h : CalcLaunch l v base a s .challenge) (g : CalcLaunch l v base b t .challenge) :
    ∃ e u z, List.length e ≤ Crypto.Kzg.Challenge.RISCV64.stepBound ∧ Hashing base s e u ∧ Hashing base t e z ∧
      Calculate l v base a u .evaluate ∧ Calculate l v base b z .evaluate := by
  have left := p.hash h
  have right := q.hash g
  obtain ⟨u,z,e,r,w⟩ := hash_pair p.entry h left q.entry g right same
  obtain ⟨x,a1,eq1,f1⟩ := r.lift (p.geometry h) s rfl
  obtain ⟨y,a2,eq2,f2⟩ := w.lift (q.geometry g) t rfl
  subst u z
  exact ⟨e,x,y,r.bound,.pass a1,.pass a2,
    hash_back p.entry h left r a1 f1,hash_back q.entry g right w a2 f2⟩

#print axioms CalcLaunch.hash_run

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
