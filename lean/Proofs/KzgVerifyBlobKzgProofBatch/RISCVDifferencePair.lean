import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceRun

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

inductive Reached (ctx : Context) (v : Input) (r : Region) (entry : CPU) :
    Nat → CPU → Prop where
  | first : Reached ctx v r entry 0 entry
  | step {i s body u} (prior : Reached ctx v r entry i s)
      (turn : Turn ctx v r i s body u) : Reached ctx v r entry (i+1) (next u)

structure Support (ctx : Context) (v : Input) (r : Region) (entry : CPU) where
  guard : ∀ {i s}, Reached ctx v r entry i s → Loops.Guard .differences ctx.profile ctx.base i v.blobs.size s
  call : ∀ {i s}, Reached ctx v r entry i s → i < v.blobs.size → Setup ctx v r i (tested s)
  exit : ∀ {i s body u}, Reached ctx v r entry i s → i < v.blobs.size →
    Body ctx v r i (tested s) body u → Exit ctx r v.blobs.size i u

variable {ctx : Context} {v : Input} {r : Region} {i : Nat}
    {s t u entry other : CPU} {a : Batch} {trace : Trace}

theorem Support.walk (h : Support ctx v r entry) (g : Support ctx v r other)
    (ready : Ready r v.capacity v.blobs.size)
    (left : Reached ctx v r entry i s) (right : Reached ctx v r other i t)
    (one : Progress v r s.mem a i) (two : Progress v r t.mem a i)
    (stack : s.reg 2 = t.reg 2) (n : Nat) (remaining : i+n = v.blobs.size) :
    ∃ trace u z, Run ctx v r i s trace u ∧ Run ctx v r i t trace z := by
  induction n generalizing i s t with
  | zero =>
    have eq : i = v.blobs.size := by omega
    have front := guard_same (h.guard left) (g.guard right) stack
    refine ⟨_,_,tested t,.stop eq (h.guard left),?_⟩
    rw [front]
    exact .stop eq (g.guard right)
  | succ n ih =>
    have lt : i < v.blobs.size := by omega
    have front := guard_same (h.guard left) (g.guard right) stack
    have sp := (h.guard left).state.2.1.trans (stack.trans (g.guard right).state.2.1.symm)
    obtain ⟨body,u,w,b,c⟩ := (h.call left lt).pair (g.call right lt) ready sp
      (guarded (h.guard left) one) (guarded (g.guard right) two) lt
    have l := Turn.mk lt (h.guard left) b (h.exit left lt b)
    have k := Turn.mk lt (g.guard right) c (g.exit right lt c)
    obtain ⟨after,pre,post,_⟩ := l.step ready one
    obtain ⟨after',pre',post',_⟩ := k.step ready two
    have last := l.exit.trace k.exit (pre.trans (stack.trans pre'.symm))
    obtain ⟨xs,f,z,p,q⟩ := ih (.step left l) (.step right k) after after'
      (post.trans (stack.trans post'.symm)) (by omega)
    refine ⟨_,f,z,.more l p,?_⟩
    rw [front,last]
    exact .more k q

theorem Support.pair (h : Support ctx v r entry) (g : Support ctx v r other)
    (ready : Ready r v.capacity v.blobs.size) (stack : entry.reg 2 = other.reg 2)
    (left : Weights.Weighted v r entry.mem a) (right : Weights.Weighted v r other.mem a) :
    ∃ trace u z, Run ctx v r 0 entry trace u ∧ Run ctx v r 0 other trace z :=
  h.walk g ready .first .first (Progress.start left) (Progress.start right) stack
    v.blobs.size (Nat.zero_add _)

#print axioms Support.walk
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage
