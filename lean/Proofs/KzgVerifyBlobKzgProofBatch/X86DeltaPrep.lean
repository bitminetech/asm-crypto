import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial cost)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.VerifyImpl (ScalarAt field)

structure Setup (ctx : Context) (r : Region) (n i : Nat) (s : Cpu) where
  first : Negative ctx r n i s
  mid : Cpu
  returned : mid = Negate.out first.cpu
  second : Canon ctx r n i mid

structure PrepTrace where
  negArgs : Events
  negBody : Events
  canonArgs : Events
  canonBody : Events

def PrepTrace.steps (tr : PrepTrace) :=
  tr.negArgs.length + tr.negBody.length + tr.canonArgs.length + tr.canonBody.length

inductive Prepare (ctx : Context) (r : Region) (n i : Nat) (s : Cpu) :
    PrepTrace → Cpu → Prop where
  | mk {e f t cap} (h : Setup ctx r n i s) (ready : Ready r cap n)
      (negRun : Negate.Path ctx h.first.cpu e) (limit : e.length ≤ 64)
      (canonRun : Serial (h.second.site.child ready) f t) :
    Prepare ctx r n i s ⟨headLog ctx true s,e,headLog ctx false h.mid,f⟩ t

variable {ctx : Context} {r : Region} {n i : Nat} {s t u : Cpu} {row other : Values}
    {v : Input} {a : Batch}

theorem Canon.kept (h : Canon ctx r v.blobs.size i s)
    (ready : Ready r v.capacity v.blobs.size)
    (input : ScalarAt (byteView s.mem) (neg r).base (-row.y)) :
    ScalarAt (byteView h.cpu.mem) (neg r).base (-row.y) := by
  have ok := ready.usable 524784 32 (by decide) (by have := ready.space;omega)
  have same : field (byteView h.cpu.mem) (neg r).base = field (byteView s.mem) (neg r).base :=
    congrArg (EthLib.Base.ByteOrder.toLE 32)
      (Crypto.Kzg.BatchInverse.scalar_same ok.valid rfl (fun q hit => h.keeps q (ok.inside q hit)))
  exact ⟨by rw [same];exact input.canonical,by rw [same];exact input.decoded⟩

theorem Negative.result (h : Negative ctx r v.blobs.size i s)
    (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row) :
    let t := Negate.out h.cpu
    t.rip = Negate.link ctx ∧ PointArgs.sp t = PointArgs.sp s ∧
    Differences.Current v r (byteView t.mem) a i row ∧ ScalarAt (byteView t.mem) (neg r).base (-row.y) := by
  obtain ⟨last,stack,ok⟩ := h.site.completed ready (h.current ready before)
  refine ⟨last,?_,ok⟩
  rw [stack,h.enter.2.2.2.2.2.1];bv_omega

theorem Setup.mid_result (h : Setup ctx r v.blobs.size i s)
    (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row) :
    h.mid.rip = Negate.link ctx ∧ PointArgs.sp h.mid = PointArgs.sp s ∧
    Differences.Current v r (byteView h.mid.mem) a i row ∧ ScalarAt (byteView h.mid.mem) (neg r).base (-row.y) := by
  rw [h.returned]
  exact h.first.result ready before

theorem head_length (ctx : Context) (s : Cpu) :
    (headLog ctx true s).length = 5 ∧ (headLog ctx false s).length = 3 := ⟨rfl,rfl⟩

theorem Prepare.result {tr : PrepTrace} (h : Prepare ctx r v.blobs.size i s tr t)
    (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row) :
    t.rip = Canonical.link ctx ∧ PointArgs.sp t = PointArgs.sp s ∧
    Differences.Current v r (byteView t.mem) a i row ∧ residue (byteView t.mem) (scalar r).base = (-row.y).val ∧
    tr.steps ≤ 72 + cost := by
  cases h with
  | mk setup room path limit run =>
    obtain ⟨_,sp,cur,val⟩ := setup.mid_result ready before
    have second := setup.second.current ready cur
    have bytes := setup.second.kept ready val
    obtain ⟨pc,stack,after,value⟩ := setup.second.site.completed ready second bytes run
    refine ⟨pc,?_,after,value,?_⟩
    · rw [stack,setup.second.enter.2.2.2.2.2.1,sp];bv_omega
    · have bound := run.path.length
      simp only [PrepTrace.steps,(head_length _ _).1,(head_length _ _).2]
      omega

theorem Setup.pair (h : Setup ctx r v.blobs.size i s) (g : Setup ctx r v.blobs.size i t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Differences.Current v r (byteView s.mem) a i row)
    (right : Differences.Current v r (byteView t.mem) a i other) :
    ∃ tr u z, Prepare ctx r v.blobs.size i s tr u ∧ Prepare ctx r v.blobs.size i t tr z := by
  obtain ⟨front,sp⟩ := h.first.toFront.pair g.first.toFront stack
  obtain ⟨e,bound,b,c⟩ := h.first.site.pair g.first.site ready (h.first.current ready left)
    (g.first.current ready right) sp
  have mid := (h.mid_result ready left).2.1.trans (stack.trans (g.mid_result ready right).2.1.symm)
  obtain ⟨args,base⟩ := h.second.toFront.pair g.second.toFront mid
  obtain ⟨f,u,z,_,d,k⟩ := h.second.site.pair g.second.site ready base
  refine ⟨_,u,z,.mk h ready b bound d,?_⟩
  rw [front,args]
  exact .mk g ready c bound k

#print axioms Canon.kept
#print axioms Negative.result
#print axioms Setup.mid_result
#print axioms head_length
#print axioms Prepare.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
