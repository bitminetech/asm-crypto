import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedPath

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (Progress Powers)
open Transcript (Randomized)
open Crypto.Kzg.BatchImages.Workspace (Ready)

variable {ctx : Context} {r : Region} {n : Nat} {v : Input} {a : Batch} {s t u : Cpu}

theorem Guard.state (h : Guard ctx n s) :
    (branch s).rip = ctx.base + (if n = 0 then 809#64 else 709#64) ∧
    PointArgs.sp (branch s) = PointArgs.sp s ∧ (branch s).mem = s.mem := by
  obtain ⟨pc,regs,ram,_⟩ := h.effect
  exact ⟨pc,congrArg (fun rs : X86.Regs => rs.get .rsp) regs,ram⟩

theorem Guard.keeps (h : Guard ctx v.blobs.size s) (init : Randomized v r (byteView s.mem) a) :
    Randomized v r (byteView (branch s).mem) a := by rw [h.state.2.2];exact init

structure Support (ctx : Context) (v : Input) (r : Region) (s : Cpu) where
  test : Guard ctx v.blobs.size s
  copy : 0 < v.blobs.size → Start ctx r v.blobs.size (branch s)
  loop : 0 < v.blobs.size → WeightStage.Support ctx v r false 1 (out (branch s))

inductive Trace where
  | empty (test : Events)
  | filled (test seed : Events) (body : WeightStage.Trace)

def Trace.steps : Trace → Nat
  | .empty t => t.length
  | .filled t l body => t.length + l.length + body.steps

inductive Run (ctx : Context) (v : Input) (r : Region) (a : Batch) (s : Cpu) :
    Trace → Cpu → Prop where
  | empty (zero : v.blobs.size = 0) (guard : Guard ctx v.blobs.size s)
      (init : Randomized v r (byteView s.mem) a) :
    Run ctx v r a s (.empty (log s)) (branch s)
  | filled {body u} (pos : 0 < v.blobs.size) (guard : Guard ctx v.blobs.size s)
      (copy : Start ctx r v.blobs.size (branch s))
      (loop : WeightStage.Complete ctx v r false a 1 (out (branch s)) body u) :
    Run ctx v r a s (.filled (log s) (events (branch s)) body) u

theorem test_length (s : Cpu) : (log s).length = 2 := by rfl
theorem seed_length (s : Cpu) : (events s).length = 12 := by rfl

theorem Run.result {l : Trace} (h : Run ctx v r a s l u) (ready : Ready r v.capacity v.blobs.size) :
    Powers v r (byteView u.mem) a ∧ u.rip = ctx.base + 809#64 ∧ PointArgs.sp u = PointArgs.sp s ∧
    l.steps ≤ 34 + WeightStage.limit (v.blobs.size-1) := by
  cases h with
  | empty zero guard init =>
    refine ⟨?_,?_,guard.state.2.1,?_⟩
    · apply Progress.finish
      rw [zero]
      exact Progress.start (guard.keeps init)
    · rw [guard.state.1,if_pos zero]
    · rw [Trace.steps,test_length];omega
  | filled pos guard copy loop =>
    refine ⟨Progress.finish loop.invariant,loop.pc,
      loop.stack.trans ((copy.effect ready pos).2.1.trans guard.state.2.1),?_⟩
    have bound := loop.cost
    rw [Trace.steps,test_length,seed_length]
    omega

theorem Support.pair (h : Support ctx v r s) (g : Support ctx v r t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Randomized v r (byteView s.mem) a) (right : Randomized v r (byteView t.mem) a) :
    ∃ trace u z, Run ctx v r a s trace u ∧ Run ctx v r a t trace z := by
  have front := h.test.trace g.test stack
  by_cases eq : v.blobs.size = 0
  · refine ⟨_,_,branch t,.empty eq h.test left,?_⟩
    rw [front]
    exact .empty eq g.test right
  have pos : 0 < v.blobs.size := by omega
  have sp := h.test.state.2.1.trans (stack.trans g.test.state.2.1.symm)
  have same := (h.copy pos).trace (g.copy pos) sp
  obtain ⟨_,ls,_,lw⟩ := (h.copy pos).effect ready pos
  obtain ⟨_,rs,_,rw⟩ := (g.copy pos).effect ready pos
  obtain ⟨body,u,z,one,two⟩ := (h.loop pos).pair (g.loop pos) ready (ls.trans (sp.trans rs.symm))
    (Progress.one (h.test.keeps left) ready pos lw) (Progress.one (g.test.keeps right) ready pos rw)
  refine ⟨_,u,z,.filled pos h.test (h.copy pos) one,?_⟩
  rw [front,same]
  exact .filled pos g.test (g.copy pos) two

#print axioms Guard.state
#print axioms Guard.keeps
#print axioms test_length
#print axioms seed_length
#print axioms Run.result
#print axioms Support.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
