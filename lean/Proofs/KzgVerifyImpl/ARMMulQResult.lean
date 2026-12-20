import Proofs.KzgVerifyImpl.ARMMulQCall
import Proofs.BlsSign.ARMMulRun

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

open Crypto.BlsG2Mul.ARM64
open Crypto.BlsSign.ARM64.Multiplier (mul_path mul_public mul_count)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

theorem mulQResult (p : Entry l arg base a) (h : Launched l arg base a s .mulQ)
    (av : Retained (memory s) (memory t))
    (r : Crypto.BlsG1Double.ARM64.ReturnFacts s t)
    (frame : ∀ u, ¬(pointRegion (Crypto.BlsG2Mul.ARM64.output s)).Contains u → ¬(Crypto.BlsG2Mul.ARM64.stackRegion s).Contains u →
      (memory t).cells u = (memory s).cells u)
    (value : BlsG2Mul.Holds (memory t) (Crypto.BlsG2Mul.ARM64.output s)
      (BlsG2Mul.reference (Crypto.BlsG2Mul.ARM64.inputScalar s) (Crypto.BlsG2Mul.ARM64.inputPoint s))) :
    At l arg base a t .mulQ := by
  have src : Crypto.BlsG2Mul.ARM64.point s = l.q := (mulQArgs h).1
  have key : Crypto.BlsG2Mul.ARM64.scalar s = l.scalar := (mulQArgs h).2.1
  have dst : Crypto.BlsG2Mul.ARM64.output s = l.work := (mulQArgs h).2.2
  rw [dst,Crypto.BlsG2Mul.ARM64.inputScalar,key,Crypto.BlsG2Mul.ARM64.inputPoint,src] at value
  rw [dst,mulQStack h] at frame
  have child : Child (stack a) 2720 ⟨l.work,288⟩ (memory s) (memory t) :=
    ⟨by change 2720 ≤ 3856;decide,av,fun u far away => frame u away far⟩
  obtain ⟨tail,data⟩ := AfterGenQ.complete h.data p.space child value
  have body : t.sp = (stack a).body := by
    rw [r.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.returns.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem mulQ_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .mulQ) (j : Launched l arg base b t .mulQ)
    (g : MulQSite (mulQBase base) s) (k : MulQSite (mulQBase base) t) (same : a.sp = b.sp) :
    ∃ e u v, List.length e ≤ Crypto.BlsG2Mul.ARM64.stepsBound ∧
      Crypto.BlsG2Mul.ARM64.LinkedExecution (mulQBase base) s e u ∧
      Crypto.BlsG2Mul.ARM64.LinkedExecution (mulQBase base) t e v ∧
      Crypto.BlsG2Neg.ARM64.samePlatform s u ∧ Crypto.BlsG2Neg.ARM64.samePlatform t v ∧
      At l arg base a u .mulQ ∧ At l arg base b v .mulQ := by
  let x := mulQCall p h g
  let y := mulQCall q j k
  have sp : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (mulQArgs h).1.trans (mulQArgs j).1.symm
  have second := (mulQArgs h).2.1.trans (mulQArgs j).2.1.symm
  have dst := (mulQArgs h).2.2.trans (mulQArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have hv : Crypto.BlsG2Mul.ARM64.Same x.cpu y.cpu := ⟨sp,first,second,dst,lk⟩
  obtain ⟨u,e,left,rx,ru,zx,fx⟩ := mul_path x
  obtain ⟨w,f,right,ry,rv,zy,fy⟩ := mul_path y
  have eq := mul_public rx ry hv
  subst f
  refine ⟨_,_,_,(mul_count rx).le,left,right,ru.platform,rv.platform,?_,?_⟩
  · refine mulQResult p h (Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained left) ru.caller ?_ zx
    intro a o k
    exact fx a (not_or.mpr ⟨o,k⟩)
  · refine mulQResult q j (Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained right) rv.caller ?_ zy
    intro a o k
    exact fy a (not_or.mpr ⟨o,k⟩)

#print axioms mulQResult
#print axioms mulQ_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
