import Proofs.KzgVerifyImpl.X86FlipCall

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

open Crypto.BlsFp2NegStandard.X86_64
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Uncompress (packed)

open Crypto.BlsG2Uncompress.X86_64 (NegReady NegCall negFamily)

variable {e : List Event}

theorem Launched.flipResult (p : Entry l arg base fast auth a) (m : Materials l base auth a)
    (h : Launched l arg fast base a s .negH) (r : NegCall (flipBase fast base) auth s e t) :
    At l arg base a t .negH := by
  have value := r.value
  rw [h.flipArgs.1,h.flipArgs.2] at value
  have outside := r.outside
  rw [h.flipStack,show destination s = ordinate l.h by unfold destination;rw [h.flipArgs.2];rfl] at outside
  have child : Child (stack a) 64 (ordinate l.h) (memory s) (memory t) :=
    ⟨by change 64 ≤ 3688;decide,Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _,
     fun u far away => congrArg (fun b => some (none,b)) (outside u away far)⟩
  obtain ⟨tail,data⟩ := (h.flipInput p m).finish p.space h.data child value
  have body : t.regs.get .rsp = (stack a).body := by
    rw [r.frame.stack,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) t :=
    ⟨body,(r.frame.saved 0).trans h.regs.setup,(r.frame.saved 1).trans h.regs.area,
      (r.frame.saved 2).trans h.regs.output,(r.frame.saved 3).trans h.regs.pairs,r.frame.live⟩
  exact ⟨⟨active,r.frame.pc.trans h.regs.link,h.trail.trans tail⟩,data⟩

theorem flip_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (m : Materials l base auth a) (n : Materials l base auth b)
    (h : Launched l arg fast base a s .negH) (j : Launched l arg fast base b t .negH)
    (g : FlipSite auth s) (k : FlipSite auth t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, List.length e ≤ 97 ∧
      LinkedReplay (negFamily (flipBase fast base)) auth s e u ∧ LinkedReplay (negFamily (flipBase fast base)) auth t e v ∧
      At l arg base a u .negH ∧ At l arg base b v .negH := by
  have sameSP : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have src := h.flipArgs.1.trans j.flipArgs.1.symm
  have dst := h.flipArgs.2.trans j.flipArgs.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have one : NegReady (flipBase fast base) auth s := ⟨h.regs.pc,flipCall p m h g,g.placed,g.grants⟩
  have two : NegReady (flipBase fast base) auth t := ⟨j.regs.pc,flipCall q n j k,k.placed,k.grants⟩
  obtain ⟨e,u,v,len,x,y⟩ := Crypto.BlsG2Uncompress.X86_64.neg_pair one two ⟨here,sameSP,dst,src,lk⟩
  exact ⟨_,_,_,len.le,x.path,y.path,h.flipResult p m x,j.flipResult q n y⟩

#print axioms Launched.flipResult
#print axioms flip_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
