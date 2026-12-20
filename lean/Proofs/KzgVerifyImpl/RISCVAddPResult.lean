import Proofs.KzgVerifyImpl.RISCVAddPCall
import Proofs.KzgG1Fft.RISCVAddRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.BlsG1Add.Standard.RISCV64
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

variable {es : List (List Access)} {v : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Call (addPBase base)}

theorem addPRetained {u : CPU} (path : Crypto.BlsG1Add.Standard.RISCV64.Path u s es t) : Retained s.mem t.mem := by
  induction path with
  | nil => exact .refl _
  | segment _ seg _ ih =>
    have stable := Crypto.BlsG2Uncompress.RISCV64.linked_stable seg
    exact Retained.trans ⟨stable.permissions,stable.keeps_read⟩ ih

theorem addPResult (p : Entry l arg base a) (h : Launched l arg base a s .addP)
    (eq : v.cpu = s) (run : Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.Run v es t) :
    At l arg base a t .addP := by
  subst s
  have av : Retained (memory v.cpu) (memory t) :=
    addPRetained run.path
  have x : (Crypto.BlsG1Add.Standard.RISCV64.layout v.cpu).first = l.area := (addPArgs h).1
  have y : (Crypto.BlsG1Add.Standard.RISCV64.layout v.cpu).second = l.work := (addPArgs h).2.1
  have z : (Crypto.BlsG1Add.Standard.RISCV64.layout v.cpu).destination = l.p := (addPArgs h).2.2
  have frame := run.frame
  rw [addPStack h,z] at frame
  have value := run.value
  unfold Crypto.BlsG1Add.Standard.RISCV64.firstPoint Crypto.BlsG1Add.Standard.RISCV64.secondPoint at value
  rw [x,y,z] at value
  have child : Child (stack a) 1504 ⟨l.p,144⟩ (memory v.cpu) (memory t) :=
    ⟨by change 1504 ≤ 3952;decide,av,frame⟩
  obtain ⟨tail,data⟩ := AfterMulP.complete h.data p.space child value
  have r := run.caller
  have body : t.reg 2#5 = (stack a).body := by
    rw [r.sp,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data,by intro bad;cases bad⟩

theorem addP_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .addP) (j : Launched l arg base b t .addP)
    (g : AddPSite s) (k : AddPSite t) (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e u v, List.length e ≤ Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.cost ∧
      Crypto.BlsG1Add.Standard.RISCV64.Path s s e u ∧
      Crypto.BlsG1Add.Standard.RISCV64.Path t t e v ∧
      At l arg base a u .addP ∧ At l arg base b v .addP := by
  let x := addPCall p h g
  let y := addPCall q j k
  have sp : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (addPArgs h).1.trans (addPArgs j).1.symm
  have second := (addPArgs h).2.1.trans (addPArgs j).2.1.symm
  have dst := (addPArgs h).2.2.trans (addPArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have hv : Crypto.BlsG1Add.Standard.RISCV64.SamePublic x.cpu y.cpu :=
    ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left⟩ := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.run x
  obtain ⟨w,f,right⟩ := Crypto.BlsG1Add.Standard.RISCV64.Ambient.Fft.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,left.path,right.path,addPResult p h rfl left,addPResult q j rfl right⟩

#print axioms addPRetained
#print axioms addPResult
#print axioms addP_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
