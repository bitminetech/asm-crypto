import Proofs.KzgVerifyImpl.X86CanonCall
import Proofs.KzgG1Fft.X86ScalarRun
import Proofs.BlsHashToG2Point.X86Push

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

open Crypto.Kzg.FrCanonical.X86_64 (inputRegion outputRegion)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial Route)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)

variable {late : Bool} {es : List Event} {v : Crypto.Kzg.FrCanonical.X86_64.Invocation (canonBase fast base)}

theorem canonAccess (_r : Serial v es t) : Retained (memory v.cpu) (memory t) := by
  exact Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _

theorem Launched.canonResult (p : Entry l arg base fast auth a) (h : Launched l arg fast base a s (canonSite late))
    (eq : v.cpu = s) (r : Serial v es t) : At l arg base a t (canonAfter late) := by
  subst s
  have av := canonAccess r
  have output : field (memory t) (outputRegion v.cpu).base =
      FrCanonical.referenceBytes (field (memory v.cpu) (inputRegion v.cpu).base) := r.bytes
  rw [h.canonIO.1,h.canonIO.2] at output
  have outside : ∀ p, ¬(Crypto.Kzg.FrCanonical.X86_64.ownedStack v.cpu).Contains p → ¬(outputRegion v.cpu).Contains p →
      (memory t).cells p = (memory v.cpu).cells p := r.outside
  rw [h.canonStack,h.canonIO.2] at outside
  have child : Child (stack a) 136 ⟨l.scalar,32⟩ (memory v.cpu) (memory t) :=
    ⟨by change 136 ≤ 3688;decide,av,outside⟩
  have start := h.data
  rw [canonOrigin] at start
  obtain ⟨tail,d⟩ := canonAdvance p.space start child output
  have keep := r.kept
  have body : t.regs.get .rsp = (stack a).body := by
    rw [keep.stack,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,keep.vals.trans h.regs.setup,keep.count.trans h.regs.area,keep.roots.trans h.regs.output,
      keep.index.trans h.regs.pairs,keep.live⟩
  have pc := keep.pc.trans h.regs.link
  refine ⟨⟨active,?_,h.trail.trans tail⟩,d⟩
  cases late <;> exact pc

theorem canon_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (h : Launched l arg fast base a s (canonSite late)) (j : Launched l arg fast base b t (canonSite late))
    (g : CanonSite (canonBase fast base) auth s) (k : CanonSite (canonBase fast base) auth t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u w, List.length e ≤ Crypto.Kzg.G1Fft.X86_64.Session.Canonical.cost ∧
      Route (canonCall p h g) e u ∧ Route (canonCall q j k) e w ∧
      At l arg base a u (canonAfter late) ∧ At l arg base b w (canonAfter late) := by
  have sameSP : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have inputs : Crypto.Kzg.FrCanonical.X86_64.SamePublic (canonCall p h g) (canonCall q j k) :=
    ⟨sameSP,h.canonArgs.1.trans j.canonArgs.1.symm,h.canonArgs.2.trans j.canonArgs.2.symm,
      h.regs.link.trans j.regs.link.symm⟩
  obtain ⟨u,e,x⟩ := Crypto.Kzg.G1Fft.X86_64.Session.Canonical.run (canonCall p h g)
  obtain ⟨w,f,y⟩ := Crypto.Kzg.G1Fft.X86_64.Session.Canonical.run (canonCall q j k)
  have sameE := Crypto.Kzg.G1Fft.X86_64.Session.Canonical.Route.public inputs x.path y.path
  subst f
  exact ⟨e,u,w,x.path.length,x.path,y.path,h.canonResult p rfl x,j.canonResult q rfl y⟩

#print axioms canonAccess
#print axioms Launched.canonResult
#print axioms canon_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
