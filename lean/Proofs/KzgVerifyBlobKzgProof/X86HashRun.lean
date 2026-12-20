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
inductive Hashing (base : Address) (auth : Authority) : Cpu → (List Event) → Cpu → Prop where
  | pass {t e} (img : Crypto.Kzg.Challenge.X86_64.Image) (c : Crypto.Kzg.Challenge.X86_64.FullInvocation img (Wrapper.Follow.target .challenge hasADX base))
      (sub : SubAuthority c.authority auth)
      (r : Crypto.Kzg.Challenge.X86_64.BlobRun c t e) : Hashing base auth c.cpu e t

theorem CalcLaunch.hash_run (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b)
    (h : CalcLaunch l v base hasADX a s .challenge) (g : CalcLaunch l v base hasADX b t .challenge)
    (df : s.flags.df = false) (dg : t.flags.df = false) :
    ∃ e u z, List.length e ≤ Crypto.Kzg.Challenge.X86_64.stepBound ∧ Hashing base auth s e u ∧ Hashing base auth t e z ∧
      Calculate l v base a u .evaluate ∧ Calculate l v base b z .evaluate := by
  obtain ⟨_,lsub,left⟩ := p.hash h
  obtain ⟨_,rsub,right⟩ := q.hash g
  obtain ⟨u,z,e,r,w⟩ := hash_pair p.entry h left df q.entry g right dg same
  exact ⟨e,u,z,r.bound,.pass img (hashCall p.entry h left df) lsub r,
    .pass img (hashCall q.entry g right dg) rsub w,
    hash_back p.entry h left df r,hash_back q.entry g right dg w⟩

#print axioms CalcLaunch.hash_run

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
