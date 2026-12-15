import Proofs.KzgBatchInverse.ARMTested

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


variable {c d : Context} {s t b v u w : State} {i : Nat} {pre x : Fr} {xs : List Fr}
  {es fs : List InstructionObservation}

def inputSlot (s : State) := s.readReg64 .x23

structure Staged (c : Context) (i : Nat) (pre x : Fr) (s t : State) : Prop where
  regs : Cursor c i 108 t
  input : (inputSlot t) = (slot c.req.source i).base
  store : Stored (slot c.req.dest i) (view s) (view t) (encodeValue pre)
  args : ProductSite.Inputs c.req c.frame i .forward (view t) pre x

structure Forward (c : Context) (i : Nat) (pre x : Fr) (s t : State) : Prop where
  regs : Cursor c i (if encodeValue x = 0 then 180 else 148) t
  ptr : Pointers c i .forward t
  store : Stored (slot c.req.dest i) (view s) (view t) (encodeValue pre)
  args : ProductSite.Inputs c.req c.frame i .forward (view t) pre x

theorem stage (a : (engine c).Down i pre (x::xs) s) (g : Passed c i 84 s t es)
    (cached : Cached c i t u) : Staged c i pre x s u := by
  have l := g.regs.layout
  have hi : i < c.req.count := a.pending.next.1
  have store : Stored (slot c.req.dest i) (view s) (view u) (encodeValue pre) := by
    have z := cached.stored
    rw [g.mem] at z
    have value : residue (view s) c.frame.product.base = encodeValue pre := a.product
    rw [value] at z
    exact z
  have ok := l.cached (x := x) hi store a.product a.pending.next.2.1
  exact ⟨cached.cursor,cached.input,store,hi,ok.1,ok.2⟩

theorem Staged.done (a : Staged c i pre x s t)
    (g : Passed c i (if encodeValue x = 0 then 180 else 148) t u es)
    (ptr : Pointers c i .forward u) : Forward c i pre x s u := by
  exact ⟨g.regs,ptr,by rw [g.mem];exact a.store,by rw [g.mem];exact a.args⟩

theorem staged_pair (same : Public c d) (a : (engine c).Down i pre (x::xs) s)
    (z : (engine d).Down i pre (x::xs) b) :
    ∃ u w, ∃ es : List InstructionObservation, c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 14 ∧
      Staged c i pre x s u ∧ Staged d i pre x b w := by
  have h : Cursor c i 76 s := a.regs
  have g : Cursor d i 76 b := z.regs
  have first := h.front_more a.pending.next.1
  have other := g.front_more z.pending.next.1
  obtain ⟨eq,len⟩ := h.front_public g same
  obtain ⟨u,w,es,p,q,bound,e,f⟩ := cache_pair same a.pending.next.1 first.regs other.regs
  have right := other.path
  rw [← eq] at right
  refine ⟨u,w,_,first.path.append p,right.append q,?_,stage a first e,stage z other f⟩
  rw [List.length_append]
  exact Nat.add_le_add len bound

theorem forward_pair (same : Public c d) (a : (engine c).Down i pre (x::xs) s)
    (z : (engine d).Down i pre (x::xs) b) :
    ∃ u w, ∃ es : List InstructionObservation, c.Path s es u ∧ d.Path b es w ∧ es.length ≤ 24 ∧
      Forward c i pre x s u ∧ Forward d i pre x b w := by
  obtain ⟨t,v,es,p,q,bound,h,g⟩ := staged_pair same a z
  obtain ⟨eq,len⟩ := h.regs.branchFront_public g.regs same h.args.bound h.input g.input
    h.args.second g.args.second
  obtain ⟨l,lp⟩ := h.regs.branchFront h.args.bound h.input h.args.second
  obtain ⟨r,rp⟩ := g.regs.branchFront g.args.bound g.input g.args.second
  have right := r.path
  rw [← eq] at right
  refine ⟨_,_,_,p.append l.path,q.append right,?_,h.done l lp,g.done r rp⟩
  rw [List.length_append]
  exact Nat.add_le_add bound len

end Crypto.Kzg.BatchInverse.ARM64
