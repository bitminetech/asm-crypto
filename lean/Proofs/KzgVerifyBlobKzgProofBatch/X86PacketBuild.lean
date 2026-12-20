import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketTwist

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketBuild
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Differences (pairs Sums Copied Added NativePacket)

inductive CopiedTo {ctx : Context} {r : Region} {s : Cpu} (h : PacketCount.Setup ctx r s) :
    Cpu → Prop where
  | done : CopiedTo h h.copy.out

inductive FinishedAt {ctx : Context} {r : Region} {s : Cpu} (h : PacketTwist.Setup ctx r s) :
    Cpu → Prop where
  | done : FinishedAt h h.out

structure Setup (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : Cpu) where
  copy : PacketCount.Setup ctx r s
  points : ∀ {m}, CopiedTo copy m → PacketPoints.Setup ctx v r cfg out m
  twist : ∀ {m e u}, CopiedTo copy m → PacketPoints.Run ctx v r cfg out m e u →
    PacketTwist.Setup ctx r u

structure Trace where
  copy : Events
  points : PacketPoints.Trace
  twist : Events

def Trace.steps (tr : Trace) := tr.copy.length + tr.points.steps + tr.twist.length
def limit (ctx : Context) := 155 + PacketPoints.limit ctx + 326

inductive Run (ctx : Context) (v : Input) (r : Region) (cfg out : Address) (s : Cpu) :
    Trace → Cpu → Prop where
  | mk {m e u f} (copy : PacketCount.Setup ctx r s) (moved : CopiedTo copy m)
      (points : PacketPoints.Run ctx v r cfg out m e u) (twist : PacketTwist.Setup ctx r u)
      (finish : FinishedAt twist f) :
    Run ctx v r cfg out s ⟨copy.trace,e,twist.trace⟩ f

variable {ctx : Context} {v : Input} {r : Region} {cfg out : Address}
    {s t u m z : Cpu} {a : Batch}

theorem copied (h : PacketCount.Setup ctx r s) (eq : CopiedTo h m)
    (ready : Ready r v.capacity v.blobs.size) (left : Sums v r (byteView s.mem) a) :
    PointArgs.sp m = PointArgs.sp s ∧ Copied v r (byteView m.mem) a ∧ h.trace.length ≤ 155 := by
  cases eq
  exact (h.result ready left).2

theorem Run.result {tr : Trace} (h : Run ctx v r cfg out s tr u)
    (ready : Ready r v.capacity v.blobs.size) (before : Sums v r (byteView s.mem) a) :
    u.rip = ctx.base + 2250#64 ∧ PointArgs.sp u = PointArgs.sp s ∧
    NativePacket (pairs r) (byteView u.mem) v.setup a ∧ tr.steps ≤ limit ctx := by
  cases h with
  | mk copy moved points twist finish =>
    obtain ⟨si,init,ci⟩ := copied copy moved ready before
    obtain ⟨_,sj,mid,cj⟩ := points.result ready init
    cases finish
    obtain ⟨pc,sk,packet,ck⟩ := twist.result ready mid
    exact ⟨pc,sk.trans (sj.trans si),packet,Nat.add_le_add (Nat.add_le_add ci cj) ck⟩

theorem Setup.join (h : Setup ctx v r cfg out s) (g : Setup ctx v r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (same : PointArgs.sp s = PointArgs.sp t)
    (left : Sums v r (byteView s.mem) a) (right : Sums v r (byteView t.mem) a)
    (one : CopiedTo h.copy m) (two : CopiedTo g.copy z) :
    ∃ tr u w, Run ctx v r cfg out s tr u ∧ Run ctx v r cfg out t tr w := by
  have head := h.copy.pair g.copy same
  obtain ⟨ls,li,_⟩ := copied h.copy one ready left
  obtain ⟨rs,ri,_⟩ := copied g.copy two ready right
  have sp := ls.trans (same.trans rs.symm)
  obtain ⟨_,_,_,b,c⟩ := (h.points one).pair (g.points two) ready sp li ri
  have mid := (b.result ready li).2.1.trans (sp.trans (c.result ready ri).2.1.symm)
  have last := (h.twist one b).pair (g.twist two c) mid
  refine ⟨_,_,(g.twist two c).out,.mk h.copy one b (h.twist one b) .done,?_⟩
  rw [head,last]
  exact .mk g.copy two c (g.twist two c) .done

theorem Setup.pair (h : Setup ctx v r cfg out s) (g : Setup ctx v r cfg out t)
    (ready : Ready r v.capacity v.blobs.size) (same : PointArgs.sp s = PointArgs.sp t)
    (left : Sums v r (byteView s.mem) a) (right : Sums v r (byteView t.mem) a) :
    ∃ tr u w, Run ctx v r cfg out s tr u ∧ Run ctx v r cfg out t tr w :=
  h.join g ready same left right .done .done

#print axioms copied
#print axioms Run.result
#print axioms Setup.join
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketBuild
