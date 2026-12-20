import Proofs.KzgVerifyImpl.RISCVFlipCall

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

open Crypto.BlsFp2NegStandard.RISCV64
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Uncompress (packed)

open Crypto.BlsG2Uncompress.RISCV64 (NegCall run_neg neg_length)

theorem Launched.flipResult (p : Entry l arg base a) (m : Materials l base a)
    (h : Launched l arg base a s .negH) (g : FlipSite s) (r : NegCall s t)
    (done : t = Crypto.BlsFp2NegStandard.RISCV64.execute s) : At l arg base a t .negH := by
  have value := r.value
  rw [h.flipArgs.1,h.flipArgs.2] at value
  have child : Child (stack a) 112 (ordinate l.h) (memory s) (memory t) := by
    refine ⟨by change 112 ≤ 3952;decide,⟨r.stable.permissions,r.stable.keeps_read⟩,?_⟩
    intro u far away
    apply r.outside
    intro hit
    rcases hit with dst|st
    · unfold destination at dst
      rw [h.flipArgs.2] at dst
      exact away dst
    · rw [h.flipStack] at st
      exact far st
  obtain ⟨tail,data⟩ := (h.flipInput p m).finish p.space h.data child value
  have f := Crypto.BlsFp2NegStandard.RISCV64.serial s (flipCall p m h g)
  rw [← done] at f
  have body : t.reg 2#5 = (stack a).body := by
    rw [f.stack,h.regs.sp,Stack.child,show (stack a).link = 0 by rfl];simp
  have active : Active l (stack a) t :=
    ⟨body,(f.restored 2).trans h.regs.setup,(f.restored 3).trans h.regs.area,
      (f.restored 4).trans h.regs.output,(f.restored 5).trans h.regs.pairs⟩
  exact ⟨⟨active,r.pc.trans h.regs.link,h.trail.trans tail⟩,data,by intro bad;cases bad⟩

theorem flip_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : Launched l arg base a s .negH) (j : Launched l arg base b t .negH)
    (g : FlipSite s) (k : FlipSite t) (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e u v, List.length e ≤ 175 ∧
      Crypto.BlsFp2NegStandard.RISCV64.Path s s e u ∧ Crypto.BlsFp2NegStandard.RISCV64.Path t t e v ∧
      Crypto.BlsG2Uncompress.RISCV64.Fixed s u ∧ Crypto.BlsG2Uncompress.RISCV64.Fixed t v ∧
      At l arg base a u .negH ∧ At l arg base b v .negH := by
  have sameSP : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp];simp only [Stack.child,Stack.body,stack,same]
  have src := h.flipArgs.1.trans j.flipArgs.1.symm
  have dst := h.flipArgs.2.trans j.flipArgs.2.symm
  have lk := h.regs.link.trans j.regs.link.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have one := flipCall p m h g
  have two := flipCall q n j k
  have x := run_neg one g.placed g.permissions
  have y := run_neg two k.placed k.permissions
  have eq := Crypto.BlsFp2NegStandard.RISCV64.public_trace one two ⟨here,sameSP,lk,dst,src⟩
  exact ⟨_,_,_,(neg_length s).le,x.path,eq.symm ▸ y.path,x.fixed,y.fixed,
    h.flipResult p m g x rfl,j.flipResult q n k y rfl⟩

#print axioms Launched.flipResult
#print axioms flip_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
