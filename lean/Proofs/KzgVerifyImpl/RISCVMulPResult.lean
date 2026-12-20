import Proofs.KzgVerifyImpl.RISCVMulPCall
import Proofs.KzgG1Fft.RISCVMulService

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

open Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsG1Double (readPoint decode coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem riscvRetained {ι : Type} {images : Crypto.RISCV64.Linked.Images ι}
    {e : List (List Access)} (path : Crypto.RISCV64.Linked.Replay images s e t) :
    Retained s.mem t.mem := by
  induction path with
  | nil => exact .refl _
  | @step s t r op events fetched grants tail ih =>
    apply Retained.trans _ ih
    cases op with
    | core op => exact ⟨funext (op.permissions s),op.keeps_read s⟩
    | _ => exact .refl _

theorem mulPResult (p : Entry l arg base a) (h : Launched l arg base a s .mulP)
    {e : List (List Access)} (path : Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s e t)
    (r : Crypto.BlsG1Double.RISCV64.ReturnFacts s t)
    (frame : ∀ u, ¬(entryStack s).Contains u → ¬(pointRegion (s.reg 12#5)).Contains u →
      (memory t).cells u = (memory s).cells u)
    (value : pointValue (memory t) (s.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference
      (readLimbs (memory s) (s.reg 11#5)).value (decode (readPoint (memory s) (s.reg 10#5))))) :
    At l arg base a t .mulP := by
  have av : Retained (memory s) (memory t) :=
    riscvRetained path
  have src := (mulPArgs h).1
  have exp := (mulPArgs h).2.1
  have dst := (mulPArgs h).2.2
  rw [src,exp,dst] at value
  rw [mulPStack h,dst] at frame
  have child : Child (stack a) 2048 ⟨l.work,144⟩ (memory s) (memory t) :=
    ⟨by change 2048 ≤ 3952;decide,av,frame⟩
  obtain ⟨tail,data⟩ := AfterGenP.complete h.data p.space child value
  have body : t.reg 2#5 = (stack a).body := by
    rw [r.sp,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data,by intro bad;cases bad⟩

theorem mulP_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .mulP) (j : Launched l arg base b t .mulP)
    (g : MulPSite s) (k : MulPSite t) (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e u v, List.length e ≤ Crypto.Kzg.G1Fft.RISCV64.Session.Multiply.cost ∧
      Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s e u ∧
      Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt t) t e v ∧
      At l arg base a u .mulP ∧ At l arg base b v .mulP := by
  let x := mulPCall p h g
  let y := mulPCall q j k
  have sp : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (mulPArgs h).1.trans (mulPArgs j).1.symm
  have second := (mulPArgs h).2.1.trans (mulPArgs j).2.1.symm
  have dst := (mulPArgs h).2.2.trans (mulPArgs j).2.2.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  obtain ⟨u,v,e,left,right,_,_,ru,rv,_,_,vu,vv,_,_,fu,fv,len⟩ :=
    Crypto.BlsG1Mul.Standard.RISCV64.ambient_entry_return_pair s t x.resources y.resources
      (Crypto.BlsG1Mul.Standard.RISCV64.caller_input x) (Crypto.BlsG1Mul.Standard.RISCV64.caller_input y) x.curve y.curve here sp dst second first
  rw [Crypto.BlsG1Mul.Standard.RISCV64.images_public _ _ here] at right
  exact ⟨_,_,_,len.le,left,right,mulPResult p h left ru fu vu,mulPResult q j right rv fv vv⟩

#print axioms riscvRetained
#print axioms mulPResult
#print axioms mulP_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
