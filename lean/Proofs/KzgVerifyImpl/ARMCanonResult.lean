import Proofs.KzgVerifyImpl.ARMCanonCall
import Proofs.KzgG1Fft.ARMScalarRun
import Proofs.BlsHashToG2Point.ARMRetain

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

open Crypto.Kzg.FrCanonical.ARM64 (inputRegion outputRegion)
open Crypto.Kzg.G1Fft.ARM64.Session.Canonical (Serial Route)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)

variable {late : Bool} {es : List InstructionObservation} {v : Crypto.Kzg.FrCanonical.ARM64.Invocation (canonBase base)}

theorem canonAccess (r : Serial v es t) : Retained (memory v.cpu) (memory t) := by
  obtain ⟨_,_,_,path,_,rfl⟩ := r.path
  exact Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained path.linked

theorem Launched.canonResult (p : Entry l arg base a) (h : Launched l arg base a s (canonSite late))
    (eq : v.cpu = s) (r : Serial v es t) : At l arg base a t (canonAfter late) := by
  subst s
  have av := canonAccess r
  have output : field (memory t) (outputRegion v.cpu).base =
      FrCanonical.referenceBytes (field (memory v.cpu) (inputRegion v.cpu).base) := r.bytes
  rw [h.canonIO.1,h.canonIO.2] at output
  have outside : ∀ p, ¬(Crypto.Kzg.FrCanonical.ARM64.stackRegion v.cpu).Contains p → ¬(outputRegion v.cpu).Contains p →
      (memory t).cells p = (memory v.cpu).cells p := r.outside
  rw [h.canonStack,h.canonIO.2] at outside
  have child : Child (stack a) 128 ⟨l.scalar,32⟩ (memory v.cpu) (memory t) :=
    ⟨by change 128 ≤ 3856;decide,av,outside⟩
  have start := h.data
  rw [canonOrigin] at start
  obtain ⟨tail,d⟩ := canonAdvance p.space start child output
  have keep := r.kept
  have body : t.sp = (stack a).body := by
    rw [keep.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl]; simp
  have active : Active l (stack a) t :=
    ⟨body,keep.vals.trans h.regs.setup,keep.count.trans h.regs.area,keep.roots.trans h.regs.output,
      keep.frame.trans h.regs.pairs,keep.live⟩
  have pc := keep.pc.trans h.regs.link
  refine ⟨⟨active,?_,h.trail.trans tail⟩,d⟩
  cases late <;> exact pc

theorem canon_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s (canonSite late)) (j : Launched l arg base b t (canonSite late))
    (g : CanonSite (canonBase base) s) (k : CanonSite (canonBase base) t)
    (same : a.sp = b.sp) :
    ∃ e u w, List.length e ≤ Crypto.Kzg.G1Fft.ARM64.Session.Canonical.cost ∧
      Route (canonCall p h g) e u ∧ Route (canonCall q j k) e w ∧
      At l arg base a u (canonAfter late) ∧ At l arg base b w (canonAfter late) := by
  have sameSP : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have inputs : Crypto.Kzg.FrCanonical.ARM64.SamePublic (canonCall p h g) (canonCall q j k) :=
    ⟨sameSP,h.canonArgs.1.trans j.canonArgs.1.symm,h.canonArgs.2.trans j.canonArgs.2.symm,
      h.regs.link.trans j.regs.link.symm⟩
  obtain ⟨u,e,x⟩ := Crypto.Kzg.G1Fft.ARM64.Session.Canonical.run (canonCall p h g)
  obtain ⟨w,f,y⟩ := Crypto.Kzg.G1Fft.ARM64.Session.Canonical.run (canonCall q j k)
  have sameE := Crypto.Kzg.G1Fft.ARM64.Session.Canonical.Route.public inputs x.path y.path
  subst f
  exact ⟨e,u,w,x.path.length,x.path,y.path,h.canonResult p rfl x,j.canonResult q rfl y⟩

#print axioms canonAccess
#print axioms Launched.canonResult
#print axioms canon_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
