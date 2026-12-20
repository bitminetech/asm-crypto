import Proofs.KzgVerifyImpl.X86AddQCall
import Proofs.KzgVerifyImpl.X86AddQNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Add.X86_64
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Double (pointRegion readPoint pointValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

variable {es : List Event} {v : Crypto.BlsG2Add.X86_64.Resources (addQBase Crypto.BlsG2Double.X86_64.hasADX base)}

theorem addQResult (p : Entry l arg base Crypto.BlsG2Double.X86_64.hasADX auth a) (h : Launched l arg Crypto.BlsG2Double.X86_64.hasADX base a s .addQ)
    (eq : v.cpu = s) (run : Addition.Run v es t) :
    At l arg base a t .addQ := by
  subst s
  have av : Retained (memory v.cpu) (memory t) := by
    exact Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _
  have x := (addQArgs h).1
  have y := (addQArgs h).2.1
  have z := (addQArgs h).2.2
  have out : (Crypto.BlsG2Add.X86_64.layout v.cpu).destination = l.q := z
  have value := run.result
  rw [x,y,z] at value
  have child : Child (stack a) 1976 ⟨l.q,288⟩ (memory v.cpu) (memory t) := by
    refine ⟨by change 1976 ≤ 3688;decide,av,?_⟩
    intro u far away
    rw [← addQStack h] at far
    have avoid : ¬(pointRegion (Crypto.BlsG2Add.X86_64.layout v.cpu).destination).Contains u := by rw [out];exact away
    exact congrArg (fun b => some (none,b)) (run.val.outside u far avoid)
  obtain ⟨tail,data⟩ := AfterMulQ.complete h.data p.space child value
  have r : Crypto.BlsG1Double.X86_64.Returned v.cpu t t := run.val.caller
  have body : t.regs.get .rsp = (stack a).body := by
    rw [r.stack,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 0).trans h.regs.setup,(r.saved 1).trans h.regs.area,(r.saved 2).trans h.regs.output,(r.saved 3).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem addQ_pair (p : Entry l arg base Crypto.BlsG2Double.X86_64.hasADX auth a) (q : Entry l arg base Crypto.BlsG2Double.X86_64.hasADX auth b)
    (h : Launched l arg Crypto.BlsG2Double.X86_64.hasADX base a s .addQ) (j : Launched l arg Crypto.BlsG2Double.X86_64.hasADX base b t .addQ)
    (g : AddQSite (addQBase Crypto.BlsG2Double.X86_64.hasADX base) auth s) (k : AddQSite (addQBase Crypto.BlsG2Double.X86_64.hasADX base) auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ Crypto.BlsG2Add.X86_64.traceBound ∧
      Crypto.BlsG2Add.X86_64.Path s auth s e u ∧
      Crypto.BlsG2Add.X86_64.Path t auth t e v ∧
      At l arg base a u .addQ ∧ At l arg base b v .addQ := by
  let x := addQCall p h g
  let y := addQCall q j k
  have sp : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (addQArgs h).1.trans (addQArgs j).1.symm
  have second := (addQArgs h).2.1.trans (addQArgs j).2.1.symm
  have dst := (addQArgs h).2.2.trans (addQArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have hv : Crypto.BlsG2Add.X86_64.SamePublic x.cpu y.cpu :=
    ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left⟩ := Addition.run x
  obtain ⟨w,f,right⟩ := Addition.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,
    addQResult p h rfl left,addQResult q j rfl right⟩

#print axioms addQResult
#print axioms addQ_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
