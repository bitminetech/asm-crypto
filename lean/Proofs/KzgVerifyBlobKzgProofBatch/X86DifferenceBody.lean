import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.X86GeneratorCopy
import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceSum

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

inductive Moved {ctx : Context} {r : Region} {s : Cpu} (g : Transport.GenSetup ctx r s) :
    Cpu → Prop where
  | done : Moved g g.one.out

structure Setup (ctx : Context) (v : Input) (r : Region) (i : Nat) (s : Cpu) where
  prep : Delta.Setup ctx r v.blobs.size i s
  copy : ∀ {l t}, Delta.Prepare ctx r v.blobs.size i s l t → Transport.GenSetup ctx r t
  mul : ∀ {l t m} (first : Delta.Prepare ctx r v.blobs.size i s l t),
    Moved (copy first) m → PointFront.MulSetup ctx r v.blobs.size i m
  add : ∀ {l t m k u} (first : Delta.Prepare ctx r v.blobs.size i s l t),
    Moved (copy first) m → PointFront.MulRun ctx r v.blobs.size i m k u →
    PointFront.SumSetup ctx r v.blobs.size i false u

structure BodyTrace where
  prep : Delta.PrepTrace
  copy : Events
  mul : PointFront.Trace
  add : PointFront.Trace

def BodyTrace.steps (tr : BodyTrace) :=
  tr.prep.steps + tr.copy.length + tr.mul.steps + tr.add.steps

def bodyLimit (ctx : Context) :=
  72 + Crypto.Kzg.G1Fft.X86_64.Session.Canonical.cost + 300 +
    (8 + GeneratorMul.limit ctx) + (8 + PointAdd.limit ctx)

inductive Body (ctx : Context) (v : Input) (r : Region) (i : Nat) (s : Cpu) :
    BodyTrace → Cpu → Prop where
  | mk {l t m k u last f} (first : Delta.Prepare ctx r v.blobs.size i s l t)
      (g : Transport.GenSetup ctx r t) (moved : Moved g m)
      (mul : PointFront.MulRun ctx r v.blobs.size i m k u)
      (add : PointFront.SumRun ctx r v.blobs.size i false u last f) :
    Body ctx v r i s ⟨l,g.trace,k,last⟩ f

variable {ctx : Context} {v : Input} {r : Region} {i : Nat} {s t u m z : Cpu}
    {a : Batch} {tr : BodyTrace}

theorem copied (g : Transport.GenSetup ctx r s) (eq : Moved g m)
    (ready : Ready r v.capacity v.blobs.size) :
    PointArgs.sp m = PointArgs.sp s ∧ Differences.Generator r (byteView s.mem) (byteView m.mem) ∧ g.trace.length ≤ 300 := by
  cases eq
  exact (g.result ready).2

theorem Body.result (h : Body ctx v r i s tr u) (ready : Ready r v.capacity v.blobs.size)
    (before : Progress v r (byteView s.mem) a i) (lt : i < v.blobs.size) :
    u.rip = PointAdd.link ctx false ∧ PointArgs.sp u = PointArgs.sp s ∧
    Progress v r (byteView u.mem) a (i+1) ∧ tr.steps ≤ bodyLimit ctx := by
  obtain ⟨row,cur⟩ := before.current lt
  cases h with
  | mk first g moved mul add =>
    obtain ⟨_,sp₁,c₁,val₁,b₁⟩ := first.result ready cur
    obtain ⟨sp₂,gen,b₂⟩ := copied g moved ready
    obtain ⟨c₂,val₂,point⟩ := gen.result ready c₁ val₁
    obtain ⟨_,sp₃,c₃,prod,b₃⟩ := mul.result ready c₂ val₂ point
    obtain ⟨pc,sp₄,done,b₄⟩ := add.result ready c₃ prod
    exact ⟨pc,sp₄.trans (sp₃.trans (sp₂.trans sp₁)),done,
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b₁ b₂) b₃) b₄⟩

theorem Setup.pair_mid (h : Setup ctx v r i s) (g : Setup ctx v r i t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    {row other : Values} (left : Differences.Current v r (byteView s.mem) a i row)
    (right : Differences.Current v r (byteView t.mem) a i other)
    {l b d} (first : Delta.Prepare ctx r v.blobs.size i s l b)
    (second : Delta.Prepare ctx r v.blobs.size i t l d)
    (one : Moved (h.copy first) m) (two : Moved (g.copy second) z) :
    ∃ trace u w, Body ctx v r i s trace u ∧ Body ctx v r i t trace w := by
  obtain ⟨_,ls,lc,lv,_⟩ := first.result ready left
  obtain ⟨_,rs,rc,rv,_⟩ := second.result ready right
  have pre := ls.trans (stack.trans rs.symm)
  have eq := ((h.copy first).pair (g.copy second) pre).1
  obtain ⟨sp₁,gen₁,_⟩ := copied (h.copy first) one ready
  obtain ⟨sp₂,gen₂,_⟩ := copied (g.copy second) two ready
  have mid := sp₁.trans (pre.trans sp₂.symm)
  obtain ⟨lc',lv',lp⟩ := gen₁.result ready lc lv
  obtain ⟨rc',rv',rp⟩ := gen₂.result ready rc rv
  obtain ⟨q,x,y,lmul,rmul⟩ := (h.mul first one).pair (g.mul second two) ready mid lp rp
  obtain ⟨_,ls',lc'',lprod,_⟩ := lmul.result ready lc' lv' lp
  obtain ⟨_,rs',rc'',rprod,_⟩ := rmul.result ready rc' rv' rp
  have li : Addition.Inputs r v.blobs.size i false (byteView x.mem) row.commitment (product row) :=
    ⟨fun _ => lc''.lt,lc''.operands.1,lprod⟩
  have ri : Addition.Inputs r v.blobs.size i false (byteView y.mem) other.commitment (product other) :=
    ⟨fun _ => rc''.lt,rc''.operands.1,rprod⟩
  obtain ⟨last,u,w,ladd,radd⟩ := (h.add first one lmul).pair (g.add second two rmul)
    ready (ls'.trans (mid.trans rs'.symm)) li ri
  refine ⟨_,u,w,.mk first (h.copy first) one lmul ladd,?_⟩
  rw [eq]
  exact .mk second (g.copy second) two rmul radd

theorem Setup.pair (h : Setup ctx v r i s) (g : Setup ctx v r i t)
    (ready : Ready r v.capacity v.blobs.size) (stack : PointArgs.sp s = PointArgs.sp t)
    (left : Progress v r (byteView s.mem) a i) (right : Progress v r (byteView t.mem) a i)
    (lt : i < v.blobs.size) :
    ∃ trace u w, Body ctx v r i s trace u ∧ Body ctx v r i t trace w := by
  obtain ⟨row,l⟩ := left.current lt
  obtain ⟨other,k⟩ := right.current lt
  obtain ⟨_,_,_,f,d⟩ := h.prep.pair g.prep ready stack l k
  exact h.pair_mid g ready stack l k f d .done .done

#print axioms copied
#print axioms Body.result
#print axioms Setup.pair_mid
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
