import Proofs.KzgVerifyBlobKzgProofBatch.X86AdditionSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointAdd
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Addition (Inputs left right result)
open Crypto.BlsG1Double (pointRegion readPoint pointValue)
open Crypto.Kzg.G1Fft (HasPoint)
open Crypto.X86_64.Linked (LinkedReplay)

variable {ctx : Context} {r : Region} {i n cap : Nat} {p : Bool} {s t : Cpu}
    {u v u' v' : Point} {e : Events}

theorem Effect.advance {b : Input} {a : Batch} {row : Values}
    (h : Effect ctx r b.blobs.size i false s t) (ready : Ready r b.capacity b.blobs.size)
    (before : Differences.Current b r (byteView s.mem) a i row)
    (input : HasPoint (byteView s.mem) (multiple r) (product row)) :
    Differences.Progress b r (byteView t.mem) a (i+1) :=
  before.add ready input h.value h.frame

#print axioms Effect.advance

namespace Scalar
abbrev Path (ctx : Context) (p : Bool) (s : Cpu) (e : Events) (t : Cpu) :=
  LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.family (target ctx p)) ctx.auth s e t

theorem Site.effect (h : Site ctx r n i p s) {c : Crypto.BlsG1Add.Standard.X86_64.Ambient.Call (target ctx p)}
    (eq : c.cpu = s) (run : Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.Run c e t) :
    Effect ctx r n i p s t := by
  subst s
  have frame := run.frame
  rw [h.dst] at frame
  have value := run.value
  unfold Crypto.BlsG1Add.Standard.X86_64.firstPoint Crypto.BlsG1Add.Standard.X86_64.secondPoint at value
  rw [h.src,h.arg,h.dst] at value
  refine ⟨run.pc.trans h.ret,run.sp,?_,value,
    fun q st out => congrArg (fun b => some (none,b)) (frame q st out),
    ⟨run.saved 0, run.saved 1, run.saved 2, run.saved 4, run.saved 5, run.saved 3⟩, run.live⟩
  intro q hit bad
  have keep := frame q (fun mem => h.away q ⟨mem,hit⟩) bad
  exact congrArg (fun b => some (none,b)) keep

theorem Site.pair (h : Site ctx r n i p s) (j : Site ctx r n i p t) (ready : Ready r cap n)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (l : Inputs r n i p (byteView s.mem) u v) (r' : Inputs r n i p (byteView t.mem) u' v') :
    ∃ e a b, List.length e ≤ Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.cost ∧
      Path ctx p s e a ∧ Path ctx p t e b ∧ Effect ctx r n i p s a ∧ Effect ctx r n i p t b := by
  let x := h.child ready l
  let y := j.child ready r'
  have first := h.src.trans j.src.symm
  have second := h.arg.trans j.arg.symm
  have dst := h.dst.trans j.dst.symm
  have lk := h.ret.trans j.ret.symm
  have here := h.pc.trans j.pc.symm
  have hv : Crypto.BlsG1Add.Standard.X86_64.SamePublic x.cpu y.cpu :=
    ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left⟩ := Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.run x
  obtain ⟨w,f,right⟩ := Crypto.BlsG1Add.Standard.X86_64.Ambient.Fft.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,h.effect rfl left,j.effect rfl right⟩

#print axioms Site.effect
#print axioms Site.pair
end Scalar

namespace ADX
abbrev Path (ctx : Context) (p : Bool) (s : Cpu) (e : Events) (t : Cpu) :=
  LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family (target ctx p)) ctx.auth s e t

theorem Site.effect (h : Site ctx r n i p s) {c : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Call (target ctx p)}
    (eq : c.cpu = s) (run : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run c e t) :
    Effect ctx r n i p s t := by
  subst s
  have frame := run.frame
  rw [h.dst] at frame
  have value := run.value
  unfold Crypto.BlsG1Add.Standard.X86_64.ADX.firstPoint Crypto.BlsG1Add.Standard.X86_64.ADX.secondPoint at value
  rw [h.src,h.arg,h.dst] at value
  refine ⟨run.pc.trans h.ret,run.sp,?_,value,
    fun q st out => congrArg (fun b => some (none,b)) (frame q st out),
    ⟨run.saved 0, run.saved 1, run.saved 2, run.saved 4, run.saved 5, run.saved 3⟩, run.live⟩
  intro q hit bad
  have keep := frame q (fun mem => h.away q ⟨mem,hit⟩) bad
  exact congrArg (fun b => some (none,b)) keep

theorem Site.pair (h : Site ctx r n i p s) (j : Site ctx r n i p t) (ready : Ready r cap n)
    (sp : PointArgs.sp s = PointArgs.sp t)
    (l : Inputs r n i p (byteView s.mem) u v) (r' : Inputs r n i p (byteView t.mem) u' v') :
    ∃ e a b, List.length e ≤ Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost ∧
      Path ctx p s e a ∧ Path ctx p t e b ∧ Effect ctx r n i p s a ∧ Effect ctx r n i p t b := by
  let x := h.child ready l
  let y := j.child ready r'
  have first := h.src.trans j.src.symm
  have second := h.arg.trans j.arg.symm
  have dst := h.dst.trans j.dst.symm
  have lk := h.ret.trans j.ret.symm
  have here := h.pc.trans j.pc.symm
  have hv : Crypto.BlsG1Add.Standard.X86_64.ADX.SamePublic x.cpu y.cpu :=
    ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run x
  obtain ⟨w,f,right⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,h.effect rfl left,j.effect rfl right⟩

#print axioms Site.effect
#print axioms Site.pair
end ADX
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointAdd
