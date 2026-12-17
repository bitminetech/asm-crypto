import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


namespace IndexMark

def Start (base : BitVec 64) (b : Buffers) (q : Request) (k : Nat) (s : Cpu) :=
  AtHead s b q .index k ∧ Located base .indexBound s

inductive EndAt (base : BitVec 64) (b : Buffers) (q : Request) : Option (Fin q.n) → Cpu → Prop
  | success {s u : Cpu} (ok : Compared s u b q .index q.n)
      (pos : Located base .indicesArgs u) : EndAt base b q none u
  | failure {i : Fin q.n} {u : Cpu} (ok : Working u b q q.m)
      (pos : Located base (.leave .badIndex) u) : EndAt base b q (some i) u

def Recorded (base : BitVec 64) (b : Buffers) (q : Request)
    (s : Cpu) (labels : List (IndexMark q)) (u : Cpu) :=
  Unchanged s u ∧ ∃ xs, Journey base b q s xs u ∧ xs.map Prod.fst = labels

def scan (base : BitVec 64) (b : Buffers) (q : Request) : Scan Cpu (IndexMark q) q.n where
  run _ := Recorded base b q
  atHead := Start base b q
  done := EndAt base b q
  ok := q.indexOK
  limit := 3
  exitCost := 1

variable {s u w : Cpu} {b : Buffers} {q : Request} {base : BitVec 64}

theorem Recorded.append {xs ys : List (IndexMark q)}
    (one : Recorded base b q s xs u) (two : Recorded base b q u ys w) :
    Recorded base b q s (xs ++ ys) w := by
  obtain ⟨a,ls,p,rfl⟩ := one
  obtain ⟨d,rs,t,rfl⟩ := two
  exact ⟨a.trans d,_,p.append t,List.map_append⟩

theorem last (valid : BranchTargets base) (start : Start base b q q.n s) :
    ∃ u, Recorded base b q s [.test q.n] u ∧ EndAt base b q none u := by
  obtain ⟨head,pos⟩ := start
  have c := head.compare (compare_target valid pos)
  have path : Journey base b q s [(.test q.n,s)] (compareCount s .index) :=
    Walk.one (b := IndexMark.test q.n) ⟨pos,head,c.stable⟩
  exact ⟨_,⟨c.stable,_,path,rfl⟩,.success c (head.exit pos valid).2.2.1⟩

theorem one (valid : BranchTargets base) (i : Fin q.n) (start : Start base b q i.val s) :
    ∃ u, Recorded base b q s (trip i) u ∧ (scan base b q).Next i u := by
  obtain ⟨head,pos⟩ := start
  obtain ⟨xs,u,path,labels,same,status⟩ := head.index_trip (i := i) pos valid
  refine ⟨u,⟨same,_,path,labels⟩,?_⟩
  cases status with
  | more good check pc => exact .inl ⟨good,check,pc⟩
  | stop bad work pc => exact .inr ⟨bad,EndAt.failure work pc⟩

theorem rules (valid : BranchTargets base) (b : Buffers) (q : Request) : (scan base b q).Rules := by
  constructor
  · intro tick s t u xs ys a d
    exact Recorded.append a d
  · intro ta tb s t left right
    obtain ⟨u,a,r⟩ := last valid left
    obtain ⟨v,d,f⟩ := last valid right
    exact ⟨u,v,[.test q.n],a,d,r,f,Nat.le_refl _⟩
  · intro i ta tb s t left right
    obtain ⟨u,a,r⟩ := one valid i left
    obtain ⟨v,d,f⟩ := one valid i right
    refine ⟨u,v,trip i,a,d,r,f,?_⟩
    change (trip i).length ≤ 3
    unfold trip
    split <;> simp

theorem pair (valid : BranchTargets base) (left : Start base b q 0 s) (right : Start base b q 0 u) :
    ∃ a d labels result, Recorded base b q s labels a ∧ Recorded base b q u labels d ∧
      Scanned q.indexOK result ∧ EndAt base b q result a ∧ EndAt base b q result d ∧
      labels.length ≤ q.n * 3 + 1 :=
  Scan.pair (rules (base := base) valid b q) 0 0 left right

#print axioms pair
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
