import Proofs.KzgVerifyBlobKzgProof.X86Through
import Proofs.KzgVerifyBlobKzgProof.X86Inspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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

variable {arg : VerifyImpl.Input}
variable {limit : Nat} {u z : Cpu} {r : Route}

variable {img : Crypto.Kzg.Challenge.X86_64.Image}

noncomputable def evaluationBound := 10 + (evalLimit hasADX + more finalBound)

theorem Plan.evaluate_then_verify (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b)
    (h : Calculate l v base a s .evaluate) (g : Calculate l v base b t .evaluate) (df : s.flags.df = false) (dg : t.flags.df = false) :
    Complete l v base auth a b s t evaluationBound := by
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.grants q.grants same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.eval_run p q same j
  have last := p.toSetup.precede q.toSetup same .proof (.inr rfl)
    (p.toSetup.verify q.toSetup same) r w ((Journey.evaluate one).direction ((Journey.wrapper left).direction df)) ((Journey.evaluate two).direction ((Journey.wrapper right).direction dg))
  exact (last.prepend m (.evaluate one) (.evaluate two)).prepend n (.wrapper left) (.wrapper right)

noncomputable def challengeBound :=
  10 + (Crypto.Kzg.Challenge.X86_64.stepBound + evaluationBound)

theorem Plan.calculate (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b)
    (h : ForChallenge l v base a s) (g : ForChallenge l v base b t) (df : s.flags.df = false) (dg : t.flags.df = false) :
    Complete l v base auth a b s t (challengeBound) := by
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.calculate.paired p.grants q.grants same g.calculate
  have dx := (Journey.wrapper left).direction df
  have dy := (Journey.wrapper right).direction dg
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.hash_run p q same j dx dy
  have last := p.evaluate_then_verify q same r w ((Journey.hash one).direction dx) ((Journey.hash two).direction dy)
  exact (last.prepend m (.hash one) (.hash two)).prepend n (.wrapper left) (.wrapper right)

noncomputable def parseBound :=
  6 + (parseLimit + (2 + (9 + challengeBound)))

theorem Plan.parse_then_calculate (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b) :
    Continue l v base auth a b .parse (parseBound) := by
  intro s t h g df dg
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.decoder.rights q.decoder.rights same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.parse_run p q same j
  obtain ⟨log,count,c1,c2⟩ := r.branch_pair p.entry q.entry w p.decoder.rights.branches
  have rest : Complete l v base auth a b (Wrapper.tested .parse u) (Wrapper.tested .parse z)
      (9 + challengeBound) := by
    by_cases ok : parseCode v = 0
    · have du := (Journey.parse one).direction ((Journey.wrapper left).direction df)
      have dz := (Journey.parse two).direction ((Journey.wrapper right).direction dg)
      exact (p.calculate q same (r.advance ok) (w.advance ok) ((Journey.wrapper c1).direction du) ((Journey.wrapper c2).direction dz)).weaken (Nat.le_add_left _ _)
    · have bad := Bypass.complete p.toSetup q.toSetup same (r.reject p.entry ok) (w.reject q.entry ok)
      exact bad.weaken (Nat.le_add_right _ _)
  have cap : log.length ≤ 2 := count.le
  exact ((rest.prepend cap (.wrapper c1) (.wrapper c2)).prepend m (.parse one) (.parse two)).prepend n
    (.wrapper left) (.wrapper right)

noncomputable def bodyBound := more (parseBound)
noncomputable def instructionBound := 14 + (5 + (9 + bodyBound))

theorem Plan.continuation (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b) :
    Continue l v base auth a b .commitment (bodyBound) :=
  p.toSetup.precede q.toSetup same .commitment (.inl rfl) (p.parse_then_calculate q same)

theorem Plan.serial (p : Plan img l v base auth a) (q : Plan img l v base auth b) (same : Same a b) :
    Complete l v base auth a b a b (instructionBound) := by
  have x := p.decoder.rights.entry
  have y := q.decoder.rights.entry
  obtain ⟨e,n,left,right⟩ := x.begin_pair y same.sp
  obtain ⟨f,m,one,two⟩ := x.first_pair y x.prepared_pc y.prepared_pc
  have rest : Complete l v base auth a b (testedA a) (testedA b) (9 + bodyBound) := by
    by_cases room : required ≤ v.capacity
    · exact (p.continuation q same (x.before room) (y.before room)
        ((Journey.wrapper one).direction ((Journey.wrapper left).direction p.direction))
        ((Journey.wrapper two).direction ((Journey.wrapper right).direction q.direction))).weaken (Nat.le_add_left _ _)
    · have bad := Nat.lt_of_not_le room
      exact (Closing.complete p.toSetup q.toSetup same (x.reject bad) (y.reject bad)).weaken (Nat.le_add_right _ _)
  have size : List.length e ≤ 14 := by rw [n];decide
  exact (rest.prepend m.le (.wrapper one) (.wrapper two)).prepend size (.wrapper left) (.wrapper right)

#print axioms Plan.evaluate_then_verify
#print axioms Plan.calculate
#print axioms Plan.parse_then_calculate
#print axioms Plan.continuation
#print axioms Plan.serial

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
