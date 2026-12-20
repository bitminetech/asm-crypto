import Proofs.KzgVerifyBlobKzgProof.ARMThrough
import Proofs.KzgVerifyBlobKzgProof.ARMInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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


variable {arg : VerifyImpl.Input}
variable {limit : Nat} {u z : State} {r : Route}

variable {img : Crypto.Kzg.Challenge.ARM64.Image}

noncomputable def evaluationBound := 10 + (evalLimit + more finalBound)

theorem Plan.evaluate_then_verify (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b)
    (h : Calculate l v base fast a s .evaluate) (g : Calculate l v base fast b t .evaluate) :
    Complete l v base fast a b s t evaluationBound := by
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.grants q.grants same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.eval_run p q same j
  have last := p.toSetup.precede q.toSetup same .proof (.inr rfl)
    (p.toSetup.verify q.toSetup same) r w
  exact (last.prepend m (.evaluate one) (.evaluate two)).prepend n (.arrange left) (.arrange right)

noncomputable def challengeBound (img : Crypto.Kzg.Challenge.ARM64.Image) (base : Address) (l : Layout) (k : Stack) :=
  10 + (hashLimit img base l k + evaluationBound)

theorem Plan.calculate (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b)
    (h : ForChallenge l v base fast a s) (g : ForChallenge l v base fast b t) :
    Complete l v base fast a b s t (challengeBound img base l (stack a)) := by
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.calculate.paired p.grants q.grants same g.calculate
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.hash_run p q same j
  have last := p.evaluate_then_verify q same r w
  exact (last.prepend m (.hash one) (.hash two)).prepend n (.arrange left) (.arrange right)

noncomputable def parseBound (img : Crypto.Kzg.Challenge.ARM64.Image) (base : Address) (l : Layout) (k : Stack) :=
  6 + (parseLimit + (2 + (9 + challengeBound img base l k)))

theorem Plan.parse_then_calculate (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b) :
    Continue l v base fast a b .parse (parseBound img base l (stack a)) := by
  intro s t h g
  obtain ⟨e,x,y,n,left,right,k,j⟩ := h.paired p.decoder.rights q.decoder.rights same g
  obtain ⟨f,u,z,m,one,two,r,w⟩ := k.parse_run p q same j
  obtain ⟨log,count,c1,c2⟩ := r.branch_pair p.entry q.entry w same.sp
  have rest : Complete l v base fast a b (Wrapper.tested .parse u) (Wrapper.tested .parse z)
      (9 + challengeBound img base l (stack a)) := by
    by_cases ok : parseCode v = 0
    · exact (p.calculate q same (r.advance ok) (w.advance ok)).weaken (Nat.le_add_left _ _)
    · have bad := Bypass.complete p.toSetup q.toSetup same (r.reject p.entry ok) (w.reject q.entry ok)
      exact bad.weaken (Nat.le_add_right _ _)
  have cap : log.length ≤ 2 := by rw [count];decide
  exact ((rest.prepend cap (.wrapper c1) (.wrapper c2)).prepend m (.parse one) (.parse two)).prepend n
    (.wrapper left) (.wrapper right)

noncomputable def bodyBound (img : Crypto.Kzg.Challenge.ARM64.Image) (base : Address) (l : Layout) (k : Stack) := more (parseBound img base l k)
noncomputable def instructionBound (img : Crypto.Kzg.Challenge.ARM64.Image) (base : Address) (l : Layout) (k : Stack) := 14 + (5 + (9 + bodyBound img base l k))

theorem Plan.continuation (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b) :
    Continue l v base fast a b .commitment (bodyBound img base l (stack a)) :=
  p.toSetup.precede q.toSetup same .commitment (.inl rfl) (p.parse_then_calculate q same)

theorem Plan.serial (p : Plan img l v base fast a) (q : Plan img l v base fast b) (same : Same a b) :
    Complete l v base fast a b a b (instructionBound img base l (stack a)) := by
  have x := p.decoder.rights.entry
  have y := q.decoder.rights.entry
  obtain ⟨e,n,left,right⟩ := x.begin_pair y same.sp
  obtain ⟨f,m,one,two⟩ := x.first_pair y same.sp x.prepared_pc y.prepared_pc
  have rest : Complete l v base fast a b (testedA a) (testedA b) (9 + bodyBound img base l (stack a)) := by
    by_cases room : required ≤ v.capacity
    · exact (p.continuation q same (x.before room) (y.before room)).weaken (Nat.le_add_left _ _)
    · have bad := Nat.lt_of_not_le room
      exact (Closing.complete p.toSetup q.toSetup same (x.reject bad) (y.reject bad)).weaken (Nat.le_add_right _ _)
  have size : List.length e ≤ 14 := by rw [n];decide
  exact (rest.prepend m.le (.wrapper one) (.wrapper two)).prepend size (.wrapper left) (.wrapper right)

#print axioms Plan.evaluate_then_verify
#print axioms Plan.calculate
#print axioms Plan.parse_then_calculate
#print axioms Plan.continuation
#print axioms Plan.serial

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
