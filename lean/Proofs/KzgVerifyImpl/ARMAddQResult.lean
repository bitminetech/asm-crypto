import Proofs.KzgVerifyImpl.ARMAddQCall
import Proofs.KzgVerifyImpl.ARMAddQNative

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

open Crypto.BlsG2Add.ARM64
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Double (pointRegion readPoint pointValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

variable {es : List InstructionObservation} {v : Crypto.BlsG2Add.ARM64.Resources (addQBase base)}

theorem addQResult (p : Entry l arg base a) (h : Launched l arg base a s .addQ)
    (eq : v.cpu = s) (run : Addition.Run v es t) :
    At l arg base a t .addQ := by
  subst s
  have av : Retained (memory v.cpu) (memory t) := by
    exact Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained run.path
  have x := (addQArgs h).1
  have y := (addQArgs h).2.1
  have z := (addQArgs h).2.2
  have out : (Crypto.BlsG2Add.ARM64.layout v.cpu).destination = l.q := z
  have value := run.result
  rw [x,y,z] at value
  have child : Child (stack a) 2048 ⟨l.q,288⟩ (memory v.cpu) (memory t) := by
    refine ⟨by change 2048 ≤ 3856;decide,av,?_⟩
    intro u far away
    rw [← addQStack h] at far
    have avoid : ¬(pointRegion (Crypto.BlsG2Add.ARM64.layout v.cpu).destination).Contains u := by rw [out];exact away
    exact run.frame u (not_or.mpr ⟨avoid,far⟩)
  obtain ⟨tail,data⟩ := AfterMulQ.complete h.data p.space child value
  have r := run.caller
  have body : t.sp = (stack a).body := by
    rw [r.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.returns.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem addQ_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .addQ) (j : Launched l arg base b t .addQ)
    (g : AddQSite (addQBase base) s) (k : AddQSite (addQBase base) t) (same : a.sp = b.sp) :
    ∃ e u v, List.length e ≤ Crypto.BlsG2Add.ARM64.stepsBound ∧
      Crypto.BlsG2Add.ARM64.LinkedExecution (addQBase base) s e u ∧
      Crypto.BlsG2Add.ARM64.LinkedExecution (addQBase base) t e v ∧
      Crypto.ARM64.Imported.ModeledCPUABI s u ∧ Crypto.ARM64.Imported.ModeledCPUABI t v ∧
      At l arg base a u .addQ ∧ At l arg base b v .addQ := by
  let x := addQCall p h g
  let y := addQCall q j k
  have sp : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (addQArgs h).1.trans (addQArgs j).1.symm
  have second := (addQArgs h).2.1.trans (addQArgs j).2.1.symm
  have dst := (addQArgs h).2.2.trans (addQArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have hv : Crypto.BlsG2Add.ARM64.SamePublic x.cpu y.cpu :=
    ⟨first,second,dst,sp,lk⟩
  obtain ⟨u,e,left⟩ := Addition.run x
  obtain ⟨w,f,right⟩ := Addition.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,left.abi,right.abi,
    addQResult p h rfl left,addQResult q j rfl right⟩

#print axioms addQResult
#print axioms addQ_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
