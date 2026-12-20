import Proofs.KzgVerifyBlobKzgProof.ARMPlan

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (callPC returnPC delta entered)


variable {img : Crypto.Kzg.Challenge.ARM64.Image}
inductive Hashing (base : Address) : State → (List InstructionObservation) → State → Prop where
  | pass {t e} (img : Crypto.Kzg.Challenge.ARM64.Image) (c : Crypto.Kzg.Challenge.ARM64.Full img (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)))
      (r : Crypto.Kzg.Challenge.ARM64.BlobRun c t e) : Hashing base c.cpu e t

open Crypto.Kzg.Challenge.ARM64 (stepBound address)
noncomputable def hashLimit (img : Crypto.Kzg.Challenge.ARM64.Image) (base : Address) (l : Layout) (k : Stack) :=
  let addr := (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge))
  stepBound + Crypto.Kzg.Challenge.ARM64.Accelerated.budget (address img addr .hash) (k.child - 96#64) (l.temp.base + 8#64) (addr + 180#64)

theorem CalcLaunch.hash_run (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b)
    (h : CalcLaunch l v base fast a s .challenge) (g : CalcLaunch l v base fast b t .challenge) :
    ∃ e u z, List.length e ≤ hashLimit img base l (stack a) ∧ Hashing base s e u ∧ Hashing base t e z ∧
      Calculate l v base fast a u .evaluate ∧ Calculate l v base fast b z .evaluate := by
  have left := p.hash h
  have right := q.hash g
  obtain ⟨u,z,e,r,w⟩ := hash_pair p.entry h left q.entry g right same
  refine ⟨e,u,z,?_,.pass img (hashCall p.entry h left) r,
    .pass img (hashCall q.entry g right) w,
    hash_back p.entry h left r p.profile,hash_back q.entry g right w q.profile⟩
  have n : e.length ≤ Crypto.Kzg.Challenge.ARM64.fullBound img (base + BitVec.ofInt 64 (Wrapper.Follow.delta .challenge)) s := r.bound
  rw [Crypto.Kzg.Challenge.ARM64.fullBound,Crypto.Kzg.Challenge.ARM64.scratchData,h.sp,h.actual.1] at n
  exact n

#print axioms CalcLaunch.hash_run

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
