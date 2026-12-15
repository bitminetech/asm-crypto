import Proofs.BlsAggregateKeys.ARMAddResources

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1AddAffine.ARM64 (SamePublic stackRegion stepsBound)
open Crypto.BlsG1AddAffine.ARM64.Ambient (Call NativeRun paired_native firstPoint secondPoint)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 18000
set_option maxHeartbeats 5400000

variable {s t u : State} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Adding.finish {c : Call (addBase s.pc)} (h : Adding s i k p q c.cpu)
    {events} (z : NativeRun c events u) : Added s i (G1.add p q) u := by
  have r := z.result
  have a := h.areas_at
  obtain ⟨_,before⟩ := h.active.path
  have preserved := a.preserved z.frame
  have value := r.value.trans h.operands.sum
  rw [a.destination] at value
  refine ⟨⟨⟨_,before.append (embed_add z.path)⟩,r.caller.stack.trans h.active.stack,r.caller.live,
    h.active.memory.trans preserved⟩,r.caller.returns.trans h.link,
    ⟨(r.caller.saved 3).trans h.regs.output,(r.caller.saved 4).trans h.regs.key,
     (r.caller.saved 5).trans h.regs.count⟩,value⟩

theorem Adding.same {b x : State} (l : Adding s i k p q t) (r : Adding b i k p q x)
    (same : Public s b) : SamePublic t x := by
  have lo : (layoutAt s).low = (layoutAt b).low := congrArg (· - 528#64) same.stack
  have sp := l.active.stack.trans ((congrArg (· - 528#64) same.stack).trans r.active.stack.symm)
  have first := l.areas.first.trans (lo.trans r.areas.first.symm)
  have second := l.areas.second.trans ((congrArg (· + 144#64) lo).trans r.areas.second.symm)
  have dest := l.areas.destination.trans ((congrArg (· + 288#64) lo).trans r.areas.destination.symm)
  refine ⟨?_,sp,l.link.trans ((congrArg (· + 172#64) same.pc).trans r.link.symm),
    (exact_point l.operands.first).trans (exact_point r.operands.first).symm,
    l.operands.second.trans r.operands.second.symm⟩
  unfold BlsG1AddAffine.ARM64.layout at first second dest ⊢
  simp only at first second dest
  rw [first,second,dest,sp]

theorem add_pair {b x : State} (same : Public s b)
    (l : Adding s i k p q t) (r : Adding b i k p q x)
    (ls : AdditionImage (addBase s.pc) s) (lb : AdditionImage (addBase b.pc) b) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e y ∧
      e.length ≤ stepsBound ∧ Added s i (G1.add p q) u ∧ Added b i (G1.add p q) y := by
  have pair {a b : Address} (eq : a = b) (x : Call a) (y : Call b) (pub : SamePublic x.cpu y.cpu) :
      ∃ u v e, NativeRun x e u ∧ NativeRun y e v ∧ e.length ≤ stepsBound := by
    subst b;exact paired_native x y pub
  obtain ⟨a,rfl⟩ := l.admit ls
  obtain ⟨d,rfl⟩ := r.admit lb
  obtain ⟨u,y,e,pa,pb,n⟩ := pair (congrArg addBase same.pc) a d (l.same r same)
  exact ⟨e,u,y,embed_add pa.path,embed_add pb.path,n,l.finish pa,r.finish pb⟩

end Crypto.BlsAggregateKeys.ARM64
