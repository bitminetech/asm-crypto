import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)


namespace IndexMark

def Start (base : BitVec 64) (b : Buffers) (q : Request) (k : Nat) (s : CPU) :=
  AtHead s b q .index k ∧ Located base .indexBound s

inductive EndAt (base : BitVec 64) (b : Buffers) (q : Request) : Option (Fin q.n) → CPU → Prop
  | success {s u : CPU} (ok : Compared s u b q .index q.n)
      (pos : Located base .indicesArgs u) : EndAt base b q none u
  | failure {i : Fin q.n} {u : CPU} (ok : Working u b q q.m)
      (pos : Located base (.leave .badIndex) u) : EndAt base b q (some i) u

def Recorded (base : BitVec 64) (b : Buffers) (q : Request)
    (s : CPU) (labels : List (IndexMark q)) (u : CPU) :=
  Unchanged s u ∧ ∃ xs, Journey base b q s xs u ∧ xs.map Prod.fst = labels

def scan (base : BitVec 64) (b : Buffers) (q : Request) : Scan CPU (IndexMark q) q.n where
  run _ := Recorded base b q
  atHead := Start base b q
  done := EndAt base b q
  ok := q.indexOK
  limit := 3
  exitCost := 1

variable {s u w : CPU} {b : Buffers} {q : Request} {base : BitVec 64}

theorem Recorded.append {xs ys : List (IndexMark q)}
    (one : Recorded base b q s xs u) (two : Recorded base b q u ys w) :
    Recorded base b q s (xs ++ ys) w := by
  obtain ⟨a,ls,p,rfl⟩ := one
  obtain ⟨d,rs,t,rfl⟩ := two
  exact ⟨a.trans d,_,p.append t,List.map_append⟩

theorem last (start : Start base b q q.n s) :
    ∃ u, Recorded base b q s [.test q.n] u ∧ EndAt base b q none u := by
  obtain ⟨head,pos⟩ := start
  have c := head.compare
  have path : Journey base b q s [(.test q.n,s)] (compareCount s .index) :=
    Walk.one (b := IndexMark.test q.n) ⟨pos,head,c.stable⟩
  exact ⟨_,⟨c.stable,_,path,rfl⟩,.success c (head.exit pos).2.2.1⟩

theorem one (i : Fin q.n) (start : Start base b q i.val s) :
    ∃ u, Recorded base b q s (trip i) u ∧ (scan base b q).Next i u := by
  obtain ⟨head,pos⟩ := start
  obtain ⟨xs,u,path,labels,same,status⟩ := head.index_trip (i := i) pos
  refine ⟨u,⟨same,_,path,labels⟩,?_⟩
  cases status with
  | more good check pc => exact .inl ⟨good,check,pc⟩
  | stop bad work pc => exact .inr ⟨bad,EndAt.failure work pc⟩

theorem rules (b : Buffers) (q : Request) : (scan base b q).Rules := by
  constructor
  · intro tick s t u xs ys a d
    exact Recorded.append a d
  · intro ta tb s t left right
    obtain ⟨u,a,r⟩ := last left
    obtain ⟨v,d,f⟩ := last right
    exact ⟨u,v,[.test q.n],a,d,r,f,Nat.le_refl _⟩
  · intro i ta tb s t left right
    obtain ⟨u,a,r⟩ := one i left
    obtain ⟨v,d,f⟩ := one i right
    refine ⟨u,v,trip i,a,d,r,f,?_⟩
    change (trip i).length ≤ 3
    unfold trip
    split <;> simp

theorem pair (left : Start base b q 0 s) (right : Start base b q 0 u) :
    ∃ a d labels result, Recorded base b q s labels a ∧ Recorded base b q u labels d ∧
      Scanned q.indexOK result ∧ EndAt base b q result a ∧ EndAt base b q result d ∧
      labels.length ≤ q.n * 3 + 1 :=
  Scan.pair (rules (base := base) b q) 0 0 left right

#print axioms pair
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
