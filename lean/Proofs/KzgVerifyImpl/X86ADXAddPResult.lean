import Proofs.KzgVerifyImpl.X86ADXAddPCall
import Proofs.KzgG1Fft.X86ADXAddRun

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

namespace ADX

open Crypto.BlsG1Add.Standard.X86_64.ADX
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Add.X86_64 (layout)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

variable {es : List Event} {v : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Call (addPBase base)}

theorem addPResult (p : Entry l arg base true auth a) (h : Launched l arg true base a s .addP)
    (eq : v.cpu = s) (run : Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.Run v es t) :
    At l arg base a t .addP := by
  subst s
  have av : Retained (memory v.cpu) (memory t) :=
    Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _
  have x : (Crypto.BlsG1Add.X86_64.layout v.cpu).first = l.area := (addPArgs h).1
  have y : (Crypto.BlsG1Add.X86_64.layout v.cpu).second = l.work := (addPArgs h).2.1
  have z : (Crypto.BlsG1Add.X86_64.layout v.cpu).destination = l.p := (addPArgs h).2.2
  have frame := run.frame
  rw [addPStack h,z] at frame
  have value := run.value
  unfold Crypto.BlsG1Add.Standard.X86_64.ADX.firstPoint Crypto.BlsG1Add.Standard.X86_64.ADX.secondPoint at value
  rw [x,y,z] at value
  have child : Child (stack a) 1384 ⟨l.p,144⟩ (memory v.cpu) (memory t) :=
    ⟨by change 1384 ≤ 3688;decide,av,fun u far away => congrArg (fun b => some (none,b)) (frame u far away)⟩
  obtain ⟨tail,data⟩ := AfterMulP.complete h.data p.space child value
  have r := run
  have body : t.regs.get .rsp = (stack a).body := by
    rw [r.sp,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 0).trans h.regs.setup,(r.saved 1).trans h.regs.area,(r.saved 2).trans h.regs.output,(r.saved 3).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem addP_pair (p : Entry l arg base true auth a) (q : Entry l arg base true auth b)
    (h : Launched l arg true base a s .addP) (j : Launched l arg true base b t .addP)
    (g : AddPSite (addPBase base) auth s) (k : AddPSite (addPBase base) auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.cost ∧
      LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family (addPBase base)) auth s e u ∧
      LinkedReplay (Crypto.BlsG1Add.Standard.X86_64.ADX.family (addPBase base)) auth t e v ∧
      At l arg base a u .addP ∧ At l arg base b v .addP := by
  let x := addPCall p h g
  let y := addPCall q j k
  have sp : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (addPArgs h).1.trans (addPArgs j).1.symm
  have second := (addPArgs h).2.1.trans (addPArgs j).2.1.symm
  have dst := (addPArgs h).2.2.trans (addPArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have hv : Crypto.BlsG1Add.Standard.X86_64.ADX.SamePublic x.cpu y.cpu :=
    ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run x
  obtain ⟨w,f,right⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,addPResult p h rfl left,addPResult q j rfl right⟩


#print axioms addPResult
#print axioms addP_pair

end ADX

end Crypto.Kzg.VerifyImpl.X86_64.Stages
