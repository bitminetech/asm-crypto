import Proofs.KzgVerifyImpl.ARMFlipCall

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

open Crypto.BlsFp2NegStandard.ARM64
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Uncompress (packed)

open Crypto.ARM64.Linked (replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted Replay)
open Crypto.BlsG2Neg.ARM64 (fp2_decodes)

def FlipPath (base : Address) (s : State) (e : List InstructionObservation) (t : State) :=
  Replay (Crypto.BlsFp2NegStandard.ARM64.program (flipBase base)) s Crypto.BlsFp2NegStandard.ARM64.code e t

theorem flipAccess {e : List InstructionObservation} (r : FlipPath base s e t) :
    Retained (memory s) (memory t) := by
  have path := replay_linked (imageAt := fun _ : Unit => Crypto.BlsFp2NegStandard.ARM64.program (flipBase base))
    (routine := ()) r (checkStraightLine_permitted fp2_decodes)
  exact Crypto.BlsHashToG2Point.ARM64.Stages.linked_retained path

theorem Launched.flipResult (p : Entry l arg base a) (m : Materials l base a)
    (h : Launched l arg base a s .negH) (g : FlipSite (flipBase base) s)
    (av : Retained (memory s) (memory t))
    (r : Crypto.BlsG2Uncompress.ARM64.Neg.Outcome (flipCall p m h g) t) : At l arg base a t .negH := by
  have cpu : (flipCall p m h g).cpu = s := by rfl
  have value := r.value
  have outside := r.frame
  rw [cpu,h.flipArgs.1,h.flipArgs.2] at value
  rw [cpu,h.flipArgs.2] at outside
  have child : Child (stack a) 0 (ordinate l.h) (memory s) (memory t) :=
    ⟨Nat.zero_le _,av,fun u _ away => outside u away⟩
  obtain ⟨tail,data⟩ := (h.flipInput p m).finish p.space h.data child value
  have body : t.sp = (stack a).body := by
    rw [r.stack,cpu,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(r.saved.regs 19 (by decide)).trans h.regs.setup,
      (r.saved.regs 20 (by decide)).trans h.regs.area,
      (r.saved.regs 21 (by decide)).trans h.regs.output,
      (r.saved.regs 22 (by decide)).trans h.regs.pairs,r.running⟩
  exact ⟨⟨active,r.ret.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem flip_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : Launched l arg base a s .negH) (j : Launched l arg base b t .negH)
    (g : FlipSite (flipBase base) s) (k : FlipSite (flipBase base) t) (same : a.sp = b.sp) :
    ∃ e u v, List.length e ≤ 60 ∧
      FlipPath base s e u ∧ FlipPath base t e v ∧
      Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved s u ∧ Crypto.AES128CTR.ARM64.RegisterFrame Crypto.AES128CTR.ARM64.nativeSaved t v ∧
      At l arg base a u .negH ∧ At l arg base b v .negH := by
  have sameSP : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have src := h.flipArgs.1.trans j.flipArgs.1.symm
  have dst := h.flipArgs.2.trans j.flipArgs.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  obtain ⟨e,left,len,x⟩ := Crypto.BlsG2Uncompress.ARM64.Neg.verified (flipCall p m h g)
  obtain ⟨f,right,_,y⟩ := Crypto.BlsG2Uncompress.ARM64.Neg.verified (flipCall q n j k)
  have eq : e = f := by
    apply Crypto.BlsFp2NegStandard.ARM64.public_trace left right
    refine ⟨here,sameSP,?_⟩
    intro r hr
    simp [BlsFpNeg.ARM64.publicArgs] at hr
    rcases hr with rfl|rfl|rfl
    · exact src
    · exact dst
    · exact lk
  subst f
  exact ⟨_,_,_,len,left,right,x.saved,y.saved,
    h.flipResult p m g (flipAccess (base := base) left) x,
    j.flipResult q n k (flipAccess (base := base) right) y⟩

#print axioms flipAccess
#print axioms Launched.flipResult
#print axioms flip_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
