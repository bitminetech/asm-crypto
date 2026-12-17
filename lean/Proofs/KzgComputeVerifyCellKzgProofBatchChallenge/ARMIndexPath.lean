import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)


variable {s u : State} {b : Buffers} {q : Request} {base : BitVec 64} {i : Fin q.n}

theorem index_steady (s : State)
    : Unchanged s (advanceLoop s .index) := by
  rw [advanceLoop,index_advance]
  exact ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩

/-- A label carries only the public cursor and the particular check.
Actual CPUs stay in the walk, so the record can be erased to a decoded path. -/
inductive IndexMark (q : Request) where
  | test (k : Nat)
  | check (i : Fin q.n)
  | back (i : Fin q.n)

namespace IndexMark

def block : IndexMark q → Block
  | .test _ => .indexBound
  | .check _ => .indexCheck
  | .back _ => .indexAdvance

def enabled (b : Buffers) (s : State) : IndexMark q → Prop
  | .test k => AtHead s b q .index k
  | .check i => AtHead s b q .index i.val
  | .back i => Working s b q q.m ∧ cursor s .index = BitVec.ofNat 64 i.val

def allowed (base : BitVec 64) (b : Buffers) (j : IndexMark q) (s : State) :=
  Located base j.block s ∧ j.enabled b s ∧ Unchanged s (j.block.eval s)

def erase (p : IndexMark q × State) := (p.1.block,p.2)

abbrev Journey (base : BitVec 64) (b : Buffers) (q : Request) :=
  Walk (allowed (q := q) base b) (fun j => j.block.eval)

theorem path {xs : List (IndexMark q × State)} (h : Journey base b q s xs u) :
    Path base s (xs.map erase) u := by
  induction h with
  | nil => exact .nil _
  | cons atPC _ ih => exact .cons atPC.1 ih

def trip (i : Fin q.n) : List (IndexMark q) :=
  [.test i.val,.check i] ++ if q.commitmentIndices[i.val].toNat < q.m then [.back i] else []

end IndexMark

inductive IndexLeg (base : BitVec 64) (b : Buffers) (q : Request) (i : Fin q.n) (s : State) : Prop
  | more (good : q.indexOK i) (head : AtHead s b q .index (i.val+1))
      (pc : Located base .indexBound s)
  | stop (bad : ¬ q.indexOK i) (work : Working s b q q.m)
      (pc : Located base (.leave .badIndex) s)

theorem AtHead.index_trip (a : AtHead s b q .index i.val)
    (pos : Located base .indexBound s)
    (read : s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true) :
    ∃ xs u, IndexMark.Journey base b q s xs u ∧ xs.map Prod.fst = IndexMark.trip i ∧ Unchanged s u ∧ IndexLeg base b q i u := by
  obtain ⟨_,c,check⟩ := a.item i.isLt pos
  let v := compareCount s .index
  let w := runDecoded (readIndex ++ indexBad) v
  have position : Located base .indexCheck v := check
  have test : IndexMark.Journey base b q s [(.test i.val,s)] v :=
    Walk.one (b := IndexMark.test i.val) ⟨pos,a,c.stable⟩
  unfold Located at position
  have ok : v.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true := by
    unfold v
    rw [c.stable.memory]
    exact read
  obtain ⟨dest,kept,work,counter⟩ := c.index_check (i := i) ok
  change w.pc = v.pc + _ at dest
  have part : IndexMark.Journey base b q v [(.check i,v)] w :=
    Walk.one (b := IndexMark.check i) ⟨check,c.head,kept⟩
  have steady := c.stable.trans kept
  rw [position,BitVec.add_assoc] at dest
  by_cases good : q.commitmentIndices[i.val].toNat < q.m
  · rw [if_pos good] at dest
    have next : Located base (nextBlock .index) w := dest
    obtain ⟨_,head,pc⟩ := Working.next (p := .index) (i := i.val) work counter i.isLt next
    have same := index_steady w
    have step : IndexMark.Journey base b q w [(.back i,w)] (advanceLoop w .index) :=
      Walk.one (b := IndexMark.back i) ⟨next,⟨work,counter⟩,same⟩
    exact ⟨_,_,(test.append part).append step,by simp [IndexMark.trip,good],
      steady.trans same,.more good head pc⟩
  · rw [if_neg good] at dest
    exact ⟨_,_,test.append part,by simp [IndexMark.trip,good],steady,.stop good work dest⟩

#print axioms IndexMark.path
#print axioms AtHead.index_trip
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
