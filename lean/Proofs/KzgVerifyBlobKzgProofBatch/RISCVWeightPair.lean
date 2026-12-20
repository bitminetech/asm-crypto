import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightRun

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Weights (Invariant)
open Crypto.Kzg.BatchImages.Workspace (Ready)

inductive Reached (ctx : Context) (v : Input) (r : Region) (p : Bool) (start : Nat)
    (entry : CPU) : Nat → CPU → Prop where
  | first : Reached ctx v r p start entry start entry
  | step {i s body u} (prior : Reached ctx v r p start entry i s)
      (turn : Turn ctx v r p i s body u) :
    Reached ctx v r p start entry (i+1) (next p u)

structure Support (ctx : Context) (v : Input) (r : Region) (p : Bool) (start : Nat)
    (entry : CPU) where
  guard : ∀ {i s}, Reached ctx v r p start entry i s → Loops.Guard (loop p) ctx.profile ctx.base i v.blobs.size s
  call : ∀ {i s}, Reached ctx v r p start entry i s → i < v.blobs.size →
    Site ctx r v.blobs.size i p (tested p s)
  exit : ∀ {i s} (h : Reached ctx v r p start entry i s) (lt : i < v.blobs.size),
    Exit ctx r v.blobs.size i p (Multiply.out (call h lt).call.cpu)

variable {ctx : Context} {v : Input} {r : Region} {p : Bool} {i start : Nat}
    {s t u entry other : CPU} {a : Batch} {trace : Trace}

theorem Support.walk (h : Support ctx v r p start entry) (g : Support ctx v r p start other)
    (left : Reached ctx v r p start entry i s) (right : Reached ctx v r p start other i t)
    (stack : s.reg 2 = t.reg 2) (n : Nat) (remaining : i+n = v.blobs.size) :
    ∃ trace u z, Run ctx v r p i s trace u ∧ Run ctx v r p i t trace z := by
  induction n generalizing i s t with
  | zero =>
    have eq : i = v.blobs.size := by omega
    have front := guard_same (h.guard left) (g.guard right) stack
    refine ⟨_,_,tested p t,.stop eq (h.guard left),?_⟩
    rw [front]
    exact .stop eq (g.guard right)
  | succ n ih =>
    have lt : i < v.blobs.size := by omega
    have front := guard_same (h.guard left) (g.guard right) stack
    have sp := (h.guard left).state.2.1.trans (stack.trans (g.guard right).state.2.1.symm)
    obtain ⟨heads,body,one,two⟩ := (h.call left lt).pair (g.call right lt) sp
    have b := Turn.mk lt (h.guard left) (h.call left lt) one (h.exit left lt)
    have c := Turn.mk lt (g.guard right) (g.call right lt) two (g.exit right lt)
    obtain ⟨_,_,ex,pre,post⟩ := b.state
    obtain ⟨_,_,ex',pre',post'⟩ := c.state
    have last := ex.trace ex' (pre.trans (stack.trans pre'.symm))
    obtain ⟨xs,f,z,l,r'⟩ := ih (.step left b) (.step right c)
      (post.trans (stack.trans post'.symm)) (by omega)
    refine ⟨_,f,z,.more b l,?_⟩
    rw [front,heads,last]
    exact .more c r'

structure Complete (ctx : Context) (v : Input) (r : Region) (p : Bool) (a : Batch)
    (start : Nat) (entry : CPU) (trace : Trace) (u : CPU) : Prop where
  run : Run ctx v r p start entry trace u
  cost : trace.steps ≤ limit (v.blobs.size - start)
  invariant : Invariant p v r u.mem a v.blobs.size
  pc : u.pc = ctx.base + BitVec.ofNat 64 (rvSite (loop p)).stop
  stack : u.reg 2 = entry.reg 2

theorem Run.finish (h : Run ctx v r p start entry trace u) (ready : Ready r v.capacity v.blobs.size)
    (before : Invariant p v r entry.mem a start) :
    Complete ctx v r p a start entry trace u := by
  obtain ⟨inv,pc,sp⟩ := h.complete ready before
  exact ⟨h,h.bound,inv,pc,sp⟩

theorem Support.pair (h : Support ctx v r p start entry) (g : Support ctx v r p start other)
    (ready : Ready r v.capacity v.blobs.size) (stack : entry.reg 2 = other.reg 2)
    (left : Invariant p v r entry.mem a start) (right : Invariant p v r other.mem a start) :
    ∃ trace u z, Complete ctx v r p a start entry trace u ∧ Complete ctx v r p a start other trace z := by
  have le := left.bound
  obtain ⟨log,u,z,b,c⟩ := h.walk g .first .first stack (v.blobs.size - start) (by omega)
  exact ⟨log,u,z,b.finish ready left,c.finish ready right⟩

#print axioms Support.walk
#print axioms Run.finish
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
