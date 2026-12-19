import Proofs.KzgVerifyImpl.RISCVNegCall
import Proofs.KzgVerifyImpl.NegStep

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

open Crypto.KzgFrNeg.RISCV64 (Invocation resultAddr inputAddr)

def negRun (s : CPU) := Crypto.KzgFrNeg.RISCV64.run s

variable {late : Bool}

theorem negOrigin (late : Bool) : origin (negSite late) = negBefore late := by
  cases late <;> rfl

theorem Launched.negResult (p : Entry l arg base a) (h : Launched l arg base a s (negSite late))
    (g : NegSite (negBase base) s) : At l arg base a (negRun s) (negAfter late) := by
  let c := negCall p h g
  have cpu : c.cpu = s := by rfl
  have eff := Neg.completed c
  rw [cpu] at eff
  obtain ⟨m,pc,regs⟩ := eff
  rw [h.negArgs.1,h.negArgs.2] at m
  have orig := h.data
  rw [negOrigin] at orig
  obtain ⟨tail,d⟩ := negAdvance p.space orig m
  have next : (negRun s).pc = base + BitVec.ofNat 64 ((negSite late).offset + 4) :=
    pc.trans ((Crypto.HMACSHA256.RISCV64.aligned_link _ g.returnAligned).trans h.regs.link)
  have body : (negRun s).reg 2#5 = (stack a).body := by
    rw [show (negRun s).reg 2#5 = s.reg 2#5 from regs 2#5 (by decide),h.regs.sp,Stack.child,
      show (stack a).link = 0 by rfl]; simp
  have active : Active l (stack a) (negRun s) :=
    ⟨body,(regs 9#5 (by decide)).trans h.regs.setup,
      (regs 18#5 (by decide)).trans h.regs.area,
      (regs 19#5 (by decide)).trans h.regs.output,
      (regs 20#5 (by decide)).trans h.regs.pairs⟩
  refine ⟨⟨active,?_,h.trail.trans tail⟩,d,by cases late <;> intro bad <;> cases bad⟩
  cases late <;> exact next

def NegPath (base : Addr) (s : CPU) (e : List (List Access)) (t : CPU) : Prop :=
  Crypto.Poly1305.RISCV64.Replay Crypto.KzgFrNeg.riscvInstructions (negBase base) s Crypto.KzgFrNeg.RISCV64.program e t

theorem neg_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s (negSite late)) (j : Launched l arg base b t (negSite late))
    (g : NegSite (negBase base) s) (k : NegSite (negBase base) t)
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e ≤ 64 ∧ NegPath base s e (negRun s) ∧ NegPath base t e (negRun t) ∧
      At l arg base a (negRun s) (negAfter late) ∧ At l arg base b (negRun t) (negAfter late) := by
  have sameSP : s.reg 2#5 = t.reg 2#5 := by
    rw [h.regs.sp,j.regs.sp]; simp only [Stack.child,Stack.body,stack,same]
  have src := h.negArgs.1.trans j.negArgs.1.symm
  have dst := h.negArgs.2.trans j.negArgs.2.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have pathS := Neg.replay (negCall p h g)
  have pathT := Neg.replay (negCall q j k)
  rw [show (negCall p h g).cpu = s by rfl] at pathS
  rw [show (negCall q j k).cpu = t by rfl] at pathT
  obtain ⟨_,_,_,l⟩ := pathS
  obtain ⟨_,_,_,r⟩ := pathT
  have sameTrace := Crypto.KzgFrNeg.RISCV64.path_public l r
    ⟨here,h.regs.link.trans j.regs.link.symm,sameSP,dst,src⟩
  have left := l.full
  have right := r.full
  rw [← sameTrace] at right
  exact ⟨_,by rw [left.event_count];decide +kernel,left,right,h.negResult p g,j.negResult q k⟩

#print axioms negOrigin
#print axioms Launched.negResult
#print axioms neg_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
