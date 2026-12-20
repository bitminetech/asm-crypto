import Proofs.KzgVerifyBlobKzgProofBatch.ARMAdditionSite

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Addition (Inputs left right result)
open Crypto.BlsG1Double (pointRegion readPoint pointValue)
open Crypto.Kzg.G1Fft (HasPoint)


variable {ctx : Context} {r : Region} {i n cap : Nat} {p : Bool} {s t : State}
    {u v u' v' : Point} {e : Events}

theorem Effect.advance {b : Input} {a : Batch} {row : Values}
    (h : Effect ctx r b.blobs.size i false s t) (ready : Ready r b.capacity b.blobs.size)
    (before : Differences.Current b r s.mem a i row)
    (input : HasPoint s.mem (multiple r) (product row)) :
    Differences.Progress b r t.mem a (i+1) :=
  before.add ready input h.value h.frame

#print axioms Effect.advance


abbrev Path (ctx : Context) (p : Bool) (s : State) (e : Events) (t : State) :=
  Crypto.BlsG1Add.Standard.ARM64.FamilyPath (target ctx p) s e t

theorem Site.effect (h : Site ctx r n i p s) {c : Crypto.BlsG1Add.Standard.ARM64.Ambient.Call (target ctx p)}
    (eq : c.cpu = s) (run : Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.Run c e t) :
    Effect ctx r n i p s t := by
  subst s
  have frame := run.frame
  rw [h.dst] at frame
  have value := run.value
  unfold Crypto.BlsG1Add.Standard.ARM64.firstPoint Crypto.BlsG1Add.Standard.ARM64.secondPoint at value
  rw [h.src,h.arg,h.dst] at value
  refine ⟨run.caller.returns.trans h.ret,run.caller.stack,?_,value,
    frame,
    ⟨run.caller.saved 2, run.caller.saved 3, run.caller.saved 4, run.caller.saved 5, run.caller.saved 6, run.caller.saved 7, run.caller.saved 8, run.caller.saved 9, run.caller.saved 11⟩, run.caller.live⟩
  intro q hit bad
  have keep := frame q (fun mem => h.away q ⟨mem,hit⟩) bad
  exact keep

theorem Site.pair (h : Site ctx r n i p s) (j : Site ctx r n i p t) (ready : Ready r cap n)
    (sp : s.sp = t.sp)
    (l : Inputs r n i p s.mem u v) (r' : Inputs r n i p t.mem u' v') :
    ∃ e a b, List.length e ≤ Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.cost ∧
      Path ctx p s e a ∧ Path ctx p t e b ∧ Effect ctx r n i p s a ∧ Effect ctx r n i p t b := by
  let x := h.child ready l
  let y := j.child ready r'
  have first := h.src.trans j.src.symm
  have second := h.arg.trans j.arg.symm
  have dst := h.dst.trans j.dst.symm
  have lk := h.ret.trans j.ret.symm
  have hv : Crypto.BlsG1Add.Standard.ARM64.SamePublic x.cpu y.cpu :=
    ⟨first,second,dst,sp,lk⟩
  obtain ⟨u,e,left⟩ := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.run x
  obtain ⟨w,f,right⟩ := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,h.effect rfl left,j.effect rfl right⟩

#print axioms Site.effect
#print axioms Site.pair

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd
