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
inductive Evaluating (base : Address) : State → (List InstructionObservation) → State → Prop where
  | pass {t e} (c : Crypto.Kzg.Evaluate.ARM64.Call (base + BitVec.ofInt 64 (Wrapper.Follow.delta .evaluate)))
      (r : Crypto.Kzg.Evaluate.ARM64.BlobRun c t e) : Evaluating base c.cpu e t

theorem CalcLaunch.eval_run (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b)
    (h : CalcLaunch l v base fast a s .evaluate) (g : CalcLaunch l v base fast b t .evaluate) :
    ∃ e u z, List.length e ≤ evalLimit ∧ Evaluating base s e u ∧ Evaluating base t e z ∧
      Before l v base fast a u .proof ∧ Before l v base fast b z .proof := by
  have left := p.evaluate h
  have right := q.evaluate g
  obtain ⟨u,z,e,r,w,len⟩ := eval_pair p.entry h left p.aligned q.entry g right q.aligned same
  exact ⟨e,u,z,len,.pass (evalCall p.entry h left p.aligned) r,
    .pass (evalCall q.entry g right q.aligned) w,
    eval_back p.entry h left p.aligned r,eval_back q.entry g right q.aligned w⟩

#print axioms CalcLaunch.eval_run

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
