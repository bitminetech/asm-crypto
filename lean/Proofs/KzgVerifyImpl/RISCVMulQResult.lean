import Proofs.KzgVerifyImpl.RISCVMulQCall
import Proofs.BlsSign.RISCVMulRun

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

open Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.BlsSign.RISCV64.Multiplier (mul_path mul_public mul_count)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

theorem mulQResult (p : Entry l arg base a) (h : Launched l arg base a s .mulQ)
    (av : Retained (memory s) (memory t))
    (r : Crypto.BlsG1Double.RISCV64.ReturnFacts s t)
    (frame : ∀ u, ¬(pointRegion (Crypto.BlsG2Mul.Standard.RISCV64.output s)).Contains u → ¬(Crypto.BlsG2Mul.Standard.RISCV64.stackRegion s).Contains u →
      (memory t).cells u = (memory s).cells u)
    (value : BlsG2Mul.Holds (memory t) (Crypto.BlsG2Mul.Standard.RISCV64.output s)
      (BlsG2Mul.reference (Crypto.BlsG2Mul.Standard.RISCV64.inputScalar s) (Crypto.BlsG2Mul.Standard.RISCV64.inputPoint s))) :
    At l arg base a t .mulQ := by
  have src : Crypto.BlsG2Mul.Standard.RISCV64.point s = l.q := (mulQArgs h).1
  have key : Crypto.BlsG2Mul.Standard.RISCV64.scalarPtr s = l.scalar := (mulQArgs h).2.1
  have dst : Crypto.BlsG2Mul.Standard.RISCV64.output s = l.work := (mulQArgs h).2.2
  rw [dst,Crypto.BlsG2Mul.Standard.RISCV64.inputScalar,key,Crypto.BlsG2Mul.Standard.RISCV64.inputPoint,src] at value
  rw [dst,mulQStack h] at frame
  have child : Child (stack a) 2752 ⟨l.work,288⟩ (memory s) (memory t) :=
    ⟨by change 2752 ≤ 3952;decide,av,fun u far away => frame u away far⟩
  obtain ⟨tail,data⟩ := AfterGenQ.complete h.data p.space child value
  have body : t.reg 2#5 = (stack a).body := by
    rw [r.sp,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data,by intro bad;cases bad⟩

theorem mulQ_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .mulQ) (j : Launched l arg base b t .mulQ)
    (g : MulQSite s) (k : MulQSite t) (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e u v, List.length e ≤ Crypto.BlsG2Mul.Standard.RISCV64.stepsBound ∧
      Crypto.RISCV64.Linked.Replay (Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s) s e u ∧
      Crypto.RISCV64.Linked.Replay (Crypto.BlsG2Mul.Standard.RISCV64.linkedAt t) t e v ∧
      At l arg base a u .mulQ ∧ At l arg base b v .mulQ := by
  let x := mulQCall p h g
  let y := mulQCall q j k
  have sp : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (mulQArgs h).1.trans (mulQArgs j).1.symm
  have second := (mulQArgs h).2.1.trans (mulQArgs j).2.1.symm
  have dst := (mulQArgs h).2.2.trans (mulQArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have hv : Crypto.BlsG2Mul.Standard.RISCV64.Same x.cpu y.cpu := ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left,rx,ru,_,zx,fx⟩ := mul_path x
  obtain ⟨w,f,right,ry,rv,_,zy,fy⟩ := mul_path y
  have eq := mul_public rx ry hv
  subst f
  refine ⟨_,_,_,(mul_count rx).le,left,right,?_,?_⟩
  · refine mulQResult p h (Crypto.BlsSign.RISCV64.Stages.mul_retained left) ru ?_ zx
    intro a o k
    exact fx a (not_or.mpr ⟨o,k⟩)
  · refine mulQResult q j (Crypto.BlsSign.RISCV64.Stages.mul_retained right) rv ?_ zy
    intro a o k
    exact fy a (not_or.mpr ⟨o,k⟩)

#print axioms mulQResult
#print axioms mulQ_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
