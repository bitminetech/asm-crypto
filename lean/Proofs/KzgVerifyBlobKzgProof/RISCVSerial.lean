import Proofs.KzgVerifyBlobKzgProof.RISCVThrough

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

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

variable {arg : VerifyImpl.Input}
variable {img : Crypto.Kzg.Challenge.RISCV64.Image}

open Crypto.RISCV64.SailPort (Machine SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
variable {e f : Log} {ops : Trace} {m n d : Machine} {x y u z r o : CPU}
  {ctx left right : Ambient sc} {tick limit : Nat}


noncomputable def evaluationBound := 10 + (evalLimit + more finalBound)

theorem Program.evaluate_then_verify (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b)
    (h : Calculate l v base a s .evaluate) (g : Calculate l v base b t .evaluate)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    Complete l v base a b left right tick m s x n t y evaluationBound := by
  obtain ⟨e,u,z,len,i,j,k,w⟩ := h.paired p.setup.grants q.setup.grants same g
  obtain ⟨d,r,k',o,one,two⟩ :=
    wrapper_pair p q h.step.trail.toEffect g.step.trail.toEffect i j lx ly left right tick
  obtain ⟨f,u',z',d',r',k₁,o',sz,first,second,i',j'⟩ :=
    k.eval_run p.setup q.setup same w (p.evalScope k) (q.evalScope w)
      one.live two.live left right (tick + (nativeEvents e).length)
  have last := p.precede q same .proof (.inr rfl) (p.verify q same) i' j' first.live second.live
    left right (tick + (nativeEvents e).length + (nativeEvents f).length)
  have m1 : (nativeEvents e).length ≤ 10 := by simpa only [nativeEvents,List.length_map] using len
  have m2 : (nativeEvents f).length ≤ evalLimit := by simpa only [nativeEvents,List.length_map] using sz
  exact (last.prepend m2 first.run second.run).prepend m1 one two

noncomputable def challengeBound := 10 + (Crypto.Kzg.Challenge.RISCV64.stepBound + evaluationBound)

theorem Program.calculate (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b)
    (h : ForChallenge l v base a s) (g : ForChallenge l v base b t)
    (lx : Live sc m s x) (ly : Live sc n t y) (left right : Ambient sc) (tick : Nat) :
    Complete l v base a b left right tick m s x n t y challengeBound := by
  obtain ⟨e,u,z,len,i,j,k,w⟩ := h.calculate.paired p.setup.grants q.setup.grants same g.calculate
  obtain ⟨d,r,k',o,one,two⟩ :=
    wrapper_pair p q h.step.trail.toEffect g.step.trail.toEffect i j lx ly left right tick
  obtain ⟨f,u',z',sz,first,second,i',j'⟩ := k.hash_run p.setup q.setup same w
  obtain ⟨d',r',a1⟩ := first.follow p k.step.trail.toEffect one.live left (tick + (nativeEvents e).length)
  obtain ⟨k₁,o',a2⟩ := second.follow q w.step.trail.toEffect two.live right (tick + (nativeEvents e).length)
  have last := p.evaluate_then_verify q same i' j' a1.live a2.live left right
    (tick + (nativeEvents e).length + (nativeEvents f).length)
  have m1 : (nativeEvents e).length ≤ 10 := by simpa only [nativeEvents,List.length_map] using len
  have m2 : (nativeEvents f).length ≤ Crypto.Kzg.Challenge.RISCV64.stepBound := by
    simpa only [nativeEvents,List.length_map] using sz
  exact (last.prepend m2 a1 a2).prepend m1 one two

noncomputable def parseBound := 6 + (parseLimit + (1 + (16 + challengeBound)))

theorem Program.parse_then_calculate (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b) :
    Continue l v base a b sc .parse parseBound := by
  intro s t x y m n h g lx ly left right tick
  obtain ⟨e,d,u,r,k,z,o,len,i,j,a1,a2⟩ := h.start p q same g lx ly left right tick
  obtain ⟨f,u',z',size,one,two,h1,h2⟩ := a1.parse_run p.setup q.setup same a2
  obtain ⟨d',r',i'⟩ := Local.follow p a1.step.trail.toEffect (.parse one) i.live left (tick + e.length)
  obtain ⟨k',o',j'⟩ := Local.follow q a2.step.trail.toEffect (.parse two) j.live right (tick + e.length)
  obtain ⟨log,bound,c1,c2⟩ := h1.branch_pair p.setup.entry q.setup.entry h2
  obtain ⟨d₁,r₁,k₁,o₁,one',two'⟩ :=
    wrapper_pair p q h1.step.trail.toEffect h2.step.trail.toEffect c1 c2
      i'.live j'.live left right (tick + e.length + (nativeEvents f).length)
  have rest : Complete l v base a b left right (tick + e.length + (nativeEvents f).length + (nativeEvents log).length)
      d₁ (Wrapper.tested .parse u') r₁ k₁ (Wrapper.tested .parse z') o₁ (16 + challengeBound) := by
    by_cases ok : parseCode v = 0
    · exact (p.calculate q same (h1.advance ok) (h2.advance ok) one'.live two'.live left right _).weaken
        (Nat.le_add_left _ _)
    · exact (Bypass.complete p q same (h1.reject p.setup.entry ok) (h2.reject q.setup.entry ok)
        one'.live two'.live left right _).weaken (Nat.le_add_right _ _)
  have count : (nativeEvents log).length ≤ 1 := by rw [nativeEvents,List.length_map,bound]
  have m2 : (nativeEvents f).length ≤ parseLimit := by simpa only [nativeEvents,List.length_map] using size
  exact ((rest.prepend count one' two').prepend m2 i' j').prepend len i j

noncomputable def bodyBound := more parseBound
noncomputable def instructionBound := 23 + (16 + bodyBound)

theorem Program.continuation (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b) :
    Continue l v base a b sc .commitment bodyBound :=
  p.precede q same .commitment (.inl rfl) (p.parse_then_calculate q same)

theorem Program.serial (p : Program img l v base sc a) (q : Program img l v base sc b) (same : Same a b)
    (lx : Live sc m a a) (ly : Live sc n b b) (left right : Ambient sc) :
    Complete l v base a b left right 0 m a a n b b instructionBound := by
  have pa := p.setup.decoder.rights.entry
  have pb := q.setup.decoder.rights.entry
  obtain ⟨e,len,i,j⟩ := pa.begin_pair pb same.sp
  obtain ⟨f,size,k,l'⟩ := pa.first_pair pb pa.prepared_pc pb.prepared_pc
  obtain ⟨d,r,k',o,one,two⟩ := wrapper_pair p q
    (Trail.refl _ _ _ _).toEffect (Trail.refl _ _ _ _).toEffect (i.append k) (j.append l') lx ly left right 0
  have rest : Complete l v base a b left right (0 + (nativeEvents (e ++ f)).length)
      d (testedA a) r k' (testedA b) o (16 + bodyBound) := by
    by_cases room : required ≤ v.capacity
    · exact (p.continuation q same (pa.before room) (pb.before room) one.live two.live left right _).weaken
        (Nat.le_add_left _ _)
    · have bad := Nat.lt_of_not_le room
      exact (Closing.complete p q same (pa.reject bad) (pb.reject bad) one.live two.live left right _).weaken
        (Nat.le_add_right _ _)
  have bound : (nativeEvents (e ++ f)).length ≤ 23 := by
    rw [nativeEvents,List.length_map,List.length_append,len,size]
  exact rest.prepend bound one two

#print axioms Program.evaluate_then_verify
#print axioms Program.calculate
#print axioms Program.parse_then_calculate
#print axioms Program.continuation
#print axioms Program.serial

end Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages
