import Proofs.KzgVerifyBlobKzgProof.RISCVEvalSchedule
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
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Allowed)
open Crypto.Kzg.Evaluate.RISCV64 (Caller ScheduledEval)
variable {m n : Machine} {x y : CPU}

inductive Evaluating (base : Address) (ctx : Ambient sc) :
    Nat → Machine → CPU → CPU → List (List Access) → Machine → CPU → CPU → Prop where
  | pass {tick m x e n t y} (c : Caller (base + BitVec.ofInt 64 (Wrapper.Follow.delta .evaluate)))
      (serial : Crypto.Kzg.Evaluate.RISCV64.BlobRun c t e) (run : ScheduledEval c ctx tick m x e n y) :
      Evaluating base ctx tick m c.cpu x e n t y

structure Evaluation (base : Address) (ctx : Ambient sc) (tick : Nat) (m : Machine) (s x : CPU)
    (e : List (List Access)) (n : Machine) (t y : CPU) : Prop where
  path : Evaluating base ctx tick m s x e n t y
  live : Live sc n t y
  system : SystemRegistersAgree m n
  rights : Allowed sc (nativeEvents e)

theorem CalcLaunch.eval_run (p : Plan img l v base sc a) (q : Plan img l v base sc b) (same : Same a b)
    (h : CalcLaunch l v base a s .evaluate) (g : CalcLaunch l v base b t .evaluate)
    (ic : Included (Crypto.Kzg.Evaluate.RISCV64.sc s) sc) (jc : Included (Crypto.Kzg.Evaluate.RISCV64.sc t) sc)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    ∃ e u z d r k o, List.length e ≤ evalLimit ∧
      Evaluation base left tick m s x e d u r ∧ Evaluation base right tick n t y e k z o ∧
      Before l v base a u .proof ∧ Before l v base b z .proof := by
  obtain ⟨_,one⟩ := p.evaluate h
  obtain ⟨_,two⟩ := q.evaluate g
  have pub := eval_same p.entry h one p.aligned q.entry g two q.aligned same
  obtain ⟨u,z,e,l',r',len⟩ := Crypto.Kzg.Evaluate.RISCV64.eval_pair pub left right tick ic jc lx ly
  obtain ⟨d,r,first,a1,b1,c1⟩ := l'.run
  obtain ⟨k,o,last,a2,b2,c2⟩ := r'.run
  exact ⟨e,u,z,d,r,k,o,len,⟨.pass _ l'.serial first,a1,b1,c1⟩,⟨.pass _ r'.serial last,a2,b2,c2⟩,
    eval_back p.entry h one p.aligned l'.serial,eval_back q.entry g two q.aligned r'.serial⟩

#print axioms CalcLaunch.eval_run

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
