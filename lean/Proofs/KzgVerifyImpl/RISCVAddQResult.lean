import Proofs.KzgVerifyImpl.RISCVAddQCall
import Proofs.KzgVerifyImpl.RISCVAddQNative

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

open Crypto.BlsG2Add.RISCV64
open Crypto.BlsG2Add (source)
open Crypto.BlsG2Double (pointRegion readPoint pointValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)

variable {es : List (List Access)} {v : Crypto.BlsG2Add.RISCV64.Caller (addQBase base)}

open Crypto.Keccak256 (byteLength)

structure AddQPlaced (base : Addr) (s : CPU) : Prop extends AddQSite s where
  suffix : ∀ i, (fits : i < Crypto.BlsG2Add.riscvReturnFetchSuffix.size) →
    s.mem.read8 (addQBase base + BitVec.ofNat 64 (byteLength Crypto.BlsG2Add.riscvInstructions + i)) =
      Crypto.BlsG2Add.riscvReturnFetchSuffix[i].toBitVec

def addQCaller (p : Entry l arg base a) (h : Launched l arg base a s .addQ)
    (g : AddQPlaced base s) : Crypto.BlsG2Add.RISCV64.Caller (addQBase base) :=
  ⟨addQCall p h g.toAddQSite,g.suffix⟩

def AddQPath (base : Addr) (s : CPU) (es : List (List Access)) (t : CPU) : Prop :=
  ∃ c : Crypto.BlsG2Add.RISCV64.Caller (addQBase base), c.cpu = s ∧
    Crypto.BlsG2Add.RISCV64.Path (Crypto.BlsG2Add.RISCV64.clip c).cpu s es t

#print axioms addQCaller

theorem addQResult (p : Entry l arg base a) (h : Launched l arg base a s .addQ)
    (eq : v.cpu = s) (run : Addition.Run v es t) :
    At l arg base a t .addQ := by
  subst s
  have av : Retained (memory v.cpu) (memory t) := by
    have keep := Crypto.BlsHashToG2Point.RISCV64.Stages.add_stable run.path
    exact ⟨keep.permissions,keep.keeps_read⟩
  have x := (addQArgs h).1
  have y := (addQArgs h).2.1
  have z := (addQArgs h).2.2
  have out : (Crypto.BlsG2Add.RISCV64.layout v.cpu).destination = l.q := z
  have value := run.result
  rw [x,y,z] at value
  have child : Child (stack a) 2064 ⟨l.q,288⟩ (memory v.cpu) (memory t) := by
    refine ⟨by change 2064 ≤ 3952;decide,av,?_⟩
    intro u far away
    rw [← addQStack h] at far
    have avoid : ¬(pointRegion (Crypto.BlsG2Add.RISCV64.layout v.cpu).destination).Contains u := by rw [out];exact away
    exact run.frame u (not_or.mpr ⟨avoid,far⟩)
  obtain ⟨tail,data⟩ := AfterMulQ.complete h.data p.space child value
  have r := run.caller
  have body : t.reg 2#5 = (stack a).body := by
    rw [r.sp,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved 2).trans h.regs.setup,(r.saved 3).trans h.regs.area,(r.saved 4).trans h.regs.output,(r.saved 5).trans h.regs.pairs⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data,by intro bad;cases bad⟩

theorem addQ_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s .addQ) (j : Launched l arg base b t .addQ)
    (g : AddQPlaced base s) (k : AddQPlaced base t) (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e u v, List.length e ≤ Crypto.BlsG2Add.RISCV64.traceBound ∧
      AddQPath base s e u ∧
      AddQPath base t e v ∧
      At l arg base a u .addQ ∧ At l arg base b v .addQ := by
  let x := addQCaller p h g
  let y := addQCaller q j k
  have sp : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have first := (addQArgs h).1.trans (addQArgs j).1.symm
  have second := (addQArgs h).2.1.trans (addQArgs j).2.1.symm
  have dst := (addQArgs h).2.2.trans (addQArgs j).2.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have hv : Crypto.BlsG2Add.RISCV64.SamePublic x.cpu y.cpu :=
    ⟨here,sp,first,second,dst,lk⟩
  obtain ⟨u,e,left⟩ := Addition.run x
  obtain ⟨w,f,right⟩ := Addition.run y
  have eq := left.public right hv
  subst f
  exact ⟨_,_,_,left.length.le,⟨x,rfl,left.path⟩,⟨y,rfl,right.path⟩,
    addQResult p h rfl left,addQResult q j rfl right⟩

#print axioms addQResult
#print axioms addQ_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
