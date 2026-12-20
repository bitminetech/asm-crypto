import Proofs.KzgVerifyImpl.X86ADXMulPCall
import Proofs.KzgG1Fft.X86ADXMulService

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

open Crypto.BlsG1Mul.Standard.X86_64.ADX
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.BlsG1Mul.Standard.X86_64 (callerOwned ScalarPublic)

theorem mulPResult (p : Entry l arg base true auth a) (h : Launched l arg true base a s .mulP)
    {e : List Event} (_path : LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (mulPBase base)) auth s e t)
    (r : Crypto.BlsG1Mul.Standard.X86_64.Returned s t t)
    (frame : ∀ u, ¬(callerOwned s).Contains u → ¬(pointOutput s).Contains u →
      (memory t).cells u = (memory s).cells u)
    (value : pointValue (memory t) (s.regs.get .rdx) = coordinates (Crypto.BlsG1Mul.reference
      (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .rsi)).value (decode (readPoint (memory s) (s.regs.get .rdi))))) :
    At l arg base a t .mulP := by
  have av : Retained (memory s) (memory t) :=
    Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _
  have src := (mulPArgs h).1
  have exp := (mulPArgs h).2.1
  have dst := (mulPArgs h).2.2
  rw [Crypto.Kzg.G1Fft.X86_64.Session.MultiplyADX.scalar_value,src,exp,dst] at value
  rw [mulPStack h,pointOutput,dst] at frame
  have child : Child (stack a) 1880 ⟨l.work,144⟩ (memory s) (memory t) :=
    ⟨by change 1880 ≤ 3688;decide,av,frame⟩
  obtain ⟨tail,data⟩ := AfterGenP.complete h.data p.space child value
  have body : t.regs.get .rsp = (stack a).body := by
    rw [r.stack,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 0).trans h.regs.setup,(r.saved 1).trans h.regs.area,(r.saved 2).trans h.regs.output,(r.saved 3).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem mulP_pair (p : Entry l arg base true auth a) (q : Entry l arg base true auth b)
    (h : Launched l arg true base a s .mulP) (j : Launched l arg true base b t .mulP)
    (g : MulPSite (mulPBase base) auth s) (k : MulPSite (mulPBase base) auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.X86_64.Session.MultiplyADX.cost ∧
      LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (mulPBase base)) auth s e u ∧
      LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (mulPBase base)) auth t e v ∧
      At l arg base a u .mulP ∧ At l arg base b v .mulP := by
  let x := mulPCall p h g
  let y := mulPCall q j k
  have sp : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (mulPArgs h).1.trans (mulPArgs j).1.symm
  have second := (mulPArgs h).2.1.trans (mulPArgs j).2.1.symm
  have dst := (mulPArgs h).2.2.trans (mulPArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have hv : Crypto.BlsG1Mul.Standard.X86_64.ScalarPublic s t := ⟨sp,first,second,dst,lk⟩
  obtain ⟨u,v,e,px,py,ru,rv,len⟩ := Crypto.BlsG1Mul.Standard.X86_64.ADX.scalar_serial_pair s t
    x.serial y.serial hv (Crypto.BlsG1Mul.Standard.X86_64.ADX.nativeInput s) (Crypto.BlsG1Mul.Standard.X86_64.ADX.nativeInput t)
    (Crypto.BlsG1Mul.Standard.X86_64.ADX.caller_input x) (Crypto.BlsG1Mul.Standard.X86_64.ADX.caller_input y)
  have left := Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
    (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset x.authority
      (Crypto.BlsG1Mul.Standard.X86_64.ADX.scopeAt (mulPBase base) x.cpu) (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (mulPBase base))) px
  have right := Crypto.BlsG1Mul.Standard.X86_64.linked_weaken
    (Crypto.BlsG1Mul.Standard.X86_64.clipped_subset y.authority
      (Crypto.BlsG1Mul.Standard.X86_64.ADX.scopeAt (mulPBase base) y.cpu) (Crypto.BlsG1Mul.Standard.X86_64.ADX.imageAt (mulPBase base))) py
  exact ⟨_,_,_,len.le,left,right,mulPResult p h left ru.returned ru.frame ru.value,
    mulPResult q j right rv.returned rv.frame rv.value⟩


#print axioms mulPResult
#print axioms mulP_pair

end ADX

end Crypto.Kzg.VerifyImpl.X86_64.Stages
