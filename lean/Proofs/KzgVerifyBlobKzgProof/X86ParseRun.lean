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
inductive Parsing (base : Address) (auth : Authority) : Cpu → (List Event) → Cpu → Prop where
  | pass {t e} (c : Crypto.Kzg.BlobToPoly.X86_64.Invocation (Wrapper.target .parse hasADX base))
      (sub : SubAuthority c.authority auth)
      (r : Crypto.Kzg.BlobToPoly.X86_64.SerialResult c t e) : Parsing base auth c.cpu e t

def parseLimit : Nat := 512 * 4096 + 22

theorem Launched.parse_run (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b)
    (h : Launched l v base hasADX a s .parse) (g : Launched l v base hasADX b t .parse) :
    ∃ e u z, List.length e ≤ parseLimit ∧ Parsing base auth s e u ∧ Parsing base auth t e z ∧
      AfterParse l v base a u ∧ AfterParse l v base b z := by
  obtain ⟨_,lsub,left⟩ := p.parse h
  obtain ⟨_,rsub,right⟩ := q.parse g
  obtain ⟨u,z,e,r,w⟩ := parse_pair p.entry h left q.entry g right same
  exact ⟨e,u,z,r.bounded,.pass (parseCall p.entry h left) lsub r,
    .pass (parseCall q.entry g right) rsub w,parse_back p.entry h left r,parse_back q.entry g right w⟩

#print axioms Launched.parse_run

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
