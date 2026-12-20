import Proofs.KzgVerifyImpl.ARMMulPCall
import Proofs.KzgG1Fft.ARMMulService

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

open Crypto.BlsG1Mul.ARM64.Standard
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem mulPResult (p : Entry l arg base a) (h : Launched l arg base a s .mulP)
    {e : List InstructionObservation} (path : Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (mulPBase base) s e t)
    (r : Crypto.BlsG1Double.ARM64.ReturnFacts s t)
    (frame : ∀ u, ¬(outerStack s).Contains u → ¬(entryOutput s).Contains u →
      (memory t).cells u = (memory s).cells u)
    (value : pointValue (memory t) (s.readReg64 .x2) = coordinates (Crypto.BlsG1Mul.reference
      (readLimbs (memory s) (s.readReg64 .x1)).value (decode (readPoint (memory s) (s.readReg64 .x0))))) :
    At l arg base a t .mulP := by
  have av : Retained (memory s) (memory t) :=
    Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained (Crypto.Kzg.G1Fft.ARM64.Session.Multiply.arm_path path)
  have src := (mulPArgs h).1
  have exp := (mulPArgs h).2.1
  have dst := (mulPArgs h).2.2
  rw [src,exp,dst] at value
  rw [mulPStack h,entryOutput,dst] at frame
  have child : Child (stack a) 1952 ⟨l.work,144⟩ (memory s) (memory t) :=
    ⟨by change 1952 ≤ 3856;decide,av,frame⟩
  obtain ⟨tail,data⟩ := AfterGenP.complete h.data p.space child value
  have body : t.sp = (stack a).body := by
    rw [r.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.returns.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem mulP_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .mulP) (j : Launched l arg base b t .mulP)
    (g : MulPSite (mulPBase base) s) (k : MulPSite (mulPBase base) t) (same : a.sp = b.sp) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.ARM64.Session.Multiply.cost ∧
      Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (mulPBase base) s e u ∧
      Crypto.BlsG1Mul.ARM64.Standard.LinkedExecution (mulPBase base) t e v ∧
      At l arg base a u .mulP ∧ At l arg base b v .mulP := by
  let x := mulPCall p h g
  let y := mulPCall q j k
  have sp : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (mulPArgs h).1.trans (mulPArgs j).1.symm
  have second := (mulPArgs h).2.1.trans (mulPArgs j).2.1.symm
  have dst := (mulPArgs h).2.2.trans (mulPArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have hv : Crypto.BlsG1Mul.ARM64.Standard.SamePublic s t := ⟨sp,dst,first,second,lk⟩
  obtain ⟨u,v,e,left,right,len,vu,vv,ru,rv,_,_,fu,fv⟩ := Crypto.BlsG1Mul.ARM64.Standard.functional_trace hv
    x.pc y.pc x.loaded y.loaded x.live y.live x.aligned y.aligned x.memory y.memory x.code y.code
    x.canonical y.canonical
  exact ⟨_,_,_,len.le,left,right,mulPResult p h left ru fu vu,mulPResult q j right rv fv vv⟩

#print axioms mulPResult
#print axioms mulP_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
