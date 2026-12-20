import Proofs.KzgVerifyImpl.X86MulQCall
import Proofs.BlsSign.X86MulRun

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

open Crypto.BlsG2Mul.Standard.X86_64
open Crypto.BlsSign.X86_64.Multiplier (mul_path mul_public mul_count)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

theorem mulQResult (p : Entry l arg base hasADX auth a) (h : Launched l arg hasADX base a s .mulQ)
    (av : Retained (memory s) (memory t))
    (r : Crypto.BlsG2Mul.Standard.X86_64.Returned s t t)
    (frame : ∀ u, ¬(pointRegion (Crypto.BlsG2Mul.Standard.X86_64.output s)).Contains u → ¬(Crypto.BlsG2Mul.Standard.X86_64.stackRegion s).Contains u →
      (memory t).cells u = (memory s).cells u)
    (value : BlsG2Mul.Holds (memory t) (Crypto.BlsG2Mul.Standard.X86_64.output s)
      (BlsG2Mul.reference (Crypto.BlsG2Mul.Standard.X86_64.inputScalar s) (Crypto.BlsG2Mul.Standard.X86_64.inputPoint s))) :
    At l arg base a t .mulQ := by
  have src : Crypto.BlsG2Mul.Standard.X86_64.point s = l.q := (mulQArgs h).1
  have key : Crypto.BlsG2Mul.Standard.X86_64.scalarPtr s = l.scalar := (mulQArgs h).2.1
  have dst : Crypto.BlsG2Mul.Standard.X86_64.output s = l.work := (mulQArgs h).2.2
  rw [dst,Crypto.BlsG2Mul.Standard.X86_64.inputScalar,key,Crypto.BlsG2Mul.Standard.X86_64.inputPoint,src] at value
  rw [dst,mulQStack h] at frame
  have read (u : Val) : Crypto.P256.ModMul.X86_64.readLimbs s.mem u =
      Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) u := by
    simp only [Crypto.P256.ModMul.X86_64.readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs,
      Crypto.X86_64.byteView_read64]
  rw [read] at value
  have child : Child (stack a) 2616 ⟨l.work,288⟩ (memory s) (memory t) :=
    ⟨by change 2616 ≤ 3688;decide,av,fun u far away => frame u away far⟩
  obtain ⟨tail,data⟩ := AfterGenQ.complete h.data p.space child value
  have body : t.regs.get .rsp = (stack a).body := by
    rw [r.stack,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 0).trans h.regs.setup,(r.saved 1).trans h.regs.area,(r.saved 2).trans h.regs.output,(r.saved 3).trans h.regs.pairs,r.live⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data⟩

def MulQPath (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  ∃ c : Crypto.BlsG2Mul.Standard.X86_64.Resources (mulQBase hasADX base), c.cpu = s ∧ c.authority = auth ∧
    Crypto.BlsG2Mul.Standard.X86_64.Path s (Crypto.BlsG2Mul.Standard.X86_64.clip c).authority s e t

theorem mulQ_pair (p : Entry l arg base hasADX auth a) (q : Entry l arg base hasADX auth b)
    (h : Launched l arg hasADX base a s .mulQ) (j : Launched l arg hasADX base b t .mulQ)
    (g : MulQSite (mulQBase hasADX base) auth s) (k : MulQSite (mulQBase hasADX base) auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ Crypto.BlsG2Mul.Standard.X86_64.stepsBound ∧
      MulQPath base auth s e u ∧
      MulQPath base auth t e v ∧
      At l arg base a u .mulQ ∧ At l arg base b v .mulQ := by
  let x := mulQCall p h g
  let y := mulQCall q j k
  have sp : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (mulQArgs h).1.trans (mulQArgs j).1.symm
  have second := (mulQArgs h).2.1.trans (mulQArgs j).2.1.symm
  have dst := (mulQArgs h).2.2.trans (mulQArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have hv : Crypto.BlsG2Mul.Standard.X86_64.Same x.cpu y.cpu := ⟨sp,first,second,dst,lk⟩
  obtain ⟨u,e,left,rx,ru⟩ := mul_path x
  obtain ⟨w,f,right,ry,rv⟩ := mul_path y
  have eq := mul_public rx ry hv
  subst f
  refine ⟨_,_,_,(mul_count rx).le,⟨x,rfl,rfl,left⟩,⟨y,rfl,rfl,right⟩,?_,?_⟩
  · refine mulQResult p h (Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _) ru.caller ?_ ru.value
    intro a o k
    exact congrArg (fun b => some (none,b)) (ru.outside a (not_or.mpr ⟨o,k⟩))
  · refine mulQResult q j (Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _) rv.caller ?_ rv.value
    intro a o k
    exact congrArg (fun b => some (none,b)) (rv.outside a (not_or.mpr ⟨o,k⟩))

#print axioms mulQResult
#print axioms mulQ_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
