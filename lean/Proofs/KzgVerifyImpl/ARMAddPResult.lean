import Proofs.KzgVerifyImpl.ARMAddPCall
import Proofs.KzgG1Fft.ARMAddRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

open Crypto.BlsG1Add.Standard.ARM64
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.ARM64 (layout)

open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

variable {es : List InstructionObservation} {v : Crypto.BlsG1Add.Standard.ARM64.Ambient.Call (addPBase base)}

theorem addPResult (p : Entry l arg base a) (h : Launched l arg base a s .addP)
    (eq : v.cpu = s) (run : Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.Run v es t) :
    At l arg base a t .addP := by
  subst s
  have av : Retained (memory v.cpu) (memory t) :=
    Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained run.path
  have x : (Crypto.BlsG1Add.ARM64.layout v.cpu).first = l.area := (addPArgs h).1
  have y : (Crypto.BlsG1Add.ARM64.layout v.cpu).second = l.work := (addPArgs h).2.1
  have z : (Crypto.BlsG1Add.ARM64.layout v.cpu).destination = l.p := (addPArgs h).2.2
  have frame := run.frame
  rw [addPStack h,z] at frame
  have value := run.value
  unfold Crypto.BlsG1Add.Standard.ARM64.firstPoint Crypto.BlsG1Add.Standard.ARM64.secondPoint at value
  rw [x,y,z] at value
  have child : Child (stack a) 1424 ⟨l.p,144⟩ (memory v.cpu) (memory t) :=
    ⟨by change 1424 ≤ 3856;decide,av,frame⟩
  obtain ⟨tail,data⟩ := AfterMulP.complete h.data p.space child value
  have r := run.caller
  have body : t.sp = (stack a).body := by
    rw [r.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.returns.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem addP_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .addP) (j : Launched l arg base b t .addP)
    (g : AddPSite (addPBase base) s) (k : AddPSite (addPBase base) t) (same : a.sp = b.sp) :
    ∃ e u v, List.length e ≤ Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.cost ∧
      Crypto.BlsG1Add.Standard.ARM64.FamilyPath (addPBase base) s e u ∧
      Crypto.BlsG1Add.Standard.ARM64.FamilyPath (addPBase base) t e v ∧
      At l arg base a u .addP ∧ At l arg base b v .addP := by
  let x := addPCall p h g
  let y := addPCall q j k
  have sp : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (addPArgs h).1.trans (addPArgs j).1.symm
  have second := (addPArgs h).2.1.trans (addPArgs j).2.1.symm
  have dst := (addPArgs h).2.2.trans (addPArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have hv : Crypto.BlsG1Add.Standard.ARM64.SamePublic x.cpu y.cpu :=
    ⟨first,second,dst,sp,lk⟩
  obtain ⟨u,e,left⟩ := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.run x
  obtain ⟨w,f,right⟩ := Crypto.BlsG1Add.Standard.ARM64.Ambient.Fft.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,addPResult p h rfl left,addPResult q j rfl right⟩

#print axioms addPResult
#print axioms addP_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
