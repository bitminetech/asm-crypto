import Proofs.KzgVerifyImpl.RISCVCanonCall
import Proofs.KzgG1Fft.RISCVScalarRun
import Proofs.BlsG2Uncompress.RISCVStable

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

open Crypto.Kzg.FrCanonical.RISCV64 (inputRegion outputRegion)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial Route)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)

variable {late : Bool} {es : List (List Access)} {v : Crypto.Kzg.FrCanonical.RISCV64.Invocation (canonBase base)}

open Crypto.BlsG2Uncompress.RISCV64 (poly_stable)
open Crypto.Kzg.FrCanonical.RISCV64 (finished native_path result_of_schedule)

theorem pairs_kept (v : Crypto.Kzg.FrCanonical.RISCV64.Invocation base) :
    (finished v.cpu).reg 20#5 = v.cpu.reg 20#5 := by
  obtain ⟨_,ret⟩ := v.native_mul
  obtain ⟨_,_,_,path⟩ := native_path v _ ret
  have result := result_of_schedule v path ret (Crypto.RISCV64.BorrowAgreement.refl _ _)
  exact result.calleeSaved 5

theorem canonAccess (r : Serial v es t) : Retained (memory v.cpu) (memory t) := by
  obtain ⟨_,_,_,path,_,rfl⟩ := r.path
  have stable := ((poly_stable path.wrapper).trans (poly_stable path.inner)).trans (poly_stable path.tail)
  exact ⟨stable.permissions,stable.keeps_read⟩

theorem Launched.canonResult (p : Entry l arg base a) (h : Launched l arg base a s (canonSite late))
    (eq : v.cpu = s) (r : Serial v es t) : At l arg base a t (canonAfter late) := by
  subst s
  have av := canonAccess r
  have output : field (memory t) (outputRegion v.cpu).base =
      FrCanonical.referenceBytes (field (memory v.cpu) (inputRegion v.cpu).base) := r.bytes
  rw [h.canonIO.1,h.canonIO.2] at output
  have outside : ∀ p, ¬(Crypto.Kzg.FrCanonical.RISCV64.stackRegion v.cpu).Contains p → ¬(outputRegion v.cpu).Contains p →
      (memory t).cells p = (memory v.cpu).cells p := r.outside
  rw [h.canonStack,h.canonIO.2] at outside
  have child : Child (stack a) 224 ⟨l.scalar,32⟩ (memory v.cpu) (memory t) :=
    ⟨by change 224 ≤ 3952;decide,av,outside⟩
  have start := h.data
  rw [canonOrigin] at start
  obtain ⟨tail,d⟩ := canonAdvance p.space start child output
  have keep := r.kept
  have body : t.reg 2#5 = (stack a).body := by
    rw [keep.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]; simp
  have pair : t.reg 20#5 = v.cpu.reg 20#5 := by
    obtain ⟨_,_,_,_,_,rfl⟩ := r.path
    exact pairs_kept v
  have active : Active l (stack a) t :=
    ⟨body,keep.vals.trans h.regs.setup,keep.count.trans h.regs.area,keep.roots.trans h.regs.output,
      pair.trans h.regs.pairs⟩
  have pc := keep.pc.trans h.regs.link
  refine ⟨⟨active,?_,h.trail.trans tail⟩,d,by cases late <;> intro bad <;> cases bad⟩
  cases late <;> exact pc

theorem canon_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s (canonSite late)) (j : Launched l arg base b t (canonSite late))
    (g : CanonSite (canonBase base) s) (k : CanonSite (canonBase base) t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e u w, List.length e ≤ Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.cost ∧
      Route (canonCall p h g) e u ∧ Route (canonCall q j k) e w ∧
      At l arg base a u (canonAfter late) ∧ At l arg base b w (canonAfter late) := by
  have sameSP : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have inputs : Crypto.Kzg.FrCanonical.RISCV64.SamePublic (canonCall p h g) (canonCall q j k) :=
    ⟨sameSP,h.canonArgs.1.trans j.canonArgs.1.symm,h.canonArgs.2.trans j.canonArgs.2.symm,
      h.regs.link.trans j.regs.link.symm⟩
  obtain ⟨u,e,x⟩ := Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.run (canonCall p h g)
  obtain ⟨w,f,y⟩ := Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.run (canonCall q j k)
  have sameE := Crypto.Kzg.G1Fft.RISCV64.Session.Canonical.Route.public inputs x.path y.path
  subst f
  exact ⟨e,u,w,x.path.length,x.path,y.path,h.canonResult p rfl x,j.canonResult q rfl y⟩

#print axioms pairs_kept
#print axioms canonAccess
#print axioms Launched.canonResult
#print axioms canon_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
