import Proofs.KzgVerifyBlobKzgProof.X86Plan

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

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

variable {img : Crypto.Kzg.Challenge.X86_64.Image}
inductive Evaluating (base : Address) (auth : Authority) : Cpu → (List Event) → Cpu → Prop where
  | pass {s t e} (child : Authority) (pc : s.rip = Wrapper.Follow.target .evaluate hasADX base) (sub : SubAuthority child auth)
      (r : Crypto.Kzg.Evaluate.X86_64.BlobRun (Crypto.Kzg.Evaluate.X86_64.blobContext (Wrapper.Follow.target .evaluate hasADX base) s hasADX child) t e) : Evaluating base auth s e t

theorem CalcLaunch.eval_run (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b)
    (h : CalcLaunch l v base hasADX a s .evaluate) (g : CalcLaunch l v base hasADX b t .evaluate) :
    ∃ e u z, List.length e ≤ evalLimit hasADX ∧ Evaluating base auth s e u ∧ Evaluating base auth t e z ∧
      Before l v base a u .proof ∧ Before l v base b z .proof := by
  obtain ⟨_,lsub,left⟩ := p.evaluate h
  obtain ⟨_,rsub,right⟩ := q.evaluate g
  obtain ⟨u,z,e,r,w,len⟩ := eval_pair p.entry h left p.aligned q.entry g right q.aligned same
  exact ⟨e,u,z,len,.pass _ h.pc lsub r,.pass _ g.pc rsub w,
    eval_back p.entry h r,eval_back q.entry g w⟩

#print axioms CalcLaunch.eval_run

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
