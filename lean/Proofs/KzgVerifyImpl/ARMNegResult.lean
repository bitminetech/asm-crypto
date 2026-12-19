import Proofs.KzgVerifyImpl.ARMNegCall
import Proofs.KzgVerifyImpl.NegStep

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

open Crypto.KzgFrNeg.ARM64 (Invocation resultAddr inputAddr)

def negRun (s : State) := Crypto.KzgFrNeg.ARM64.run s

variable {late : Bool}

theorem negOrigin (late : Bool) : origin (negSite late) = negBefore late := by
  cases late <;> rfl

theorem Launched.negResult (p : Entry l arg base a) (h : Launched l arg base a s (negSite late))
    (g : NegSite (negBase base) s) : At l arg base a (negRun s) (negAfter late) := by
  let c := negCall p h g
  have cpu : c.cpu = s := by rfl
  have eff := Neg.completed c
  rw [cpu] at eff
  obtain ⟨m,pc,rsp,live,regs⟩ := eff
  rw [h.negArgs.1,h.negArgs.2] at m
  have orig := h.data
  rw [negOrigin] at orig
  obtain ⟨tail,d⟩ := negAdvance p.space orig m
  have next : (negRun s).pc = base + BitVec.ofNat 64 ((negSite late).offset + 4) := pc.trans h.regs.link
  have body : (negRun s).sp = (stack a).body := by
    rw [show (negRun s).sp = s.sp from rsp,h.regs.sp,Stack.child,
      show (stack a).link = 0 by rfl]; simp
  have active : Active l (stack a) (negRun s) :=
    ⟨body,(regs.regs 19 (by decide)).trans h.regs.setup,
      (regs.regs 20 (by decide)).trans h.regs.area,
      (regs.regs 21 (by decide)).trans h.regs.output,
      (regs.regs 22 (by decide)).trans h.regs.pairs,live⟩
  refine ⟨⟨active,?_,h.trail.trans tail⟩,d⟩
  cases late <;> exact next

def NegPath (base : Address) (s : State) (e : List InstructionObservation) (t : State) : Prop :=
  Crypto.Poly1305.ARM64.Replay (Crypto.KzgFrNeg.ARM64.image (negBase base)) s Crypto.KzgFrNeg.ARM64.program e t

theorem neg_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : Launched l arg base a s (negSite late)) (j : Launched l arg base b t (negSite late))
    (g : NegSite (negBase base) s) (k : NegSite (negBase base) t)
    (same : a.sp = b.sp) :
    ∃ e, List.length e ≤ 64 ∧ NegPath base s e (negRun s) ∧ NegPath base t e (negRun t) ∧
      At l arg base a (negRun s) (negAfter late) ∧ At l arg base b (negRun t) (negAfter late) := by
  have sameSP : s.sp = t.sp := by
    rw [h.regs.sp,j.regs.sp]; simp only [Stack.child,Stack.body,stack,same]
  have src := h.negArgs.1.trans j.negArgs.1.symm
  have dst := h.negArgs.2.trans j.negArgs.2.symm
  have here := h.regs.pc.trans j.regs.pc.symm
  have pathS := Neg.replay (negCall p h g)
  have pathT := Neg.replay (negCall q j k)
  rw [show (negCall p h g).cpu = s by rfl] at pathS
  rw [show (negCall q j k).cpu = t by rfl] at pathT
  obtain ⟨e,left⟩ := pathS
  obtain ⟨f,right⟩ := pathT
  have sameTrace := Crypto.KzgFrNeg.ARM64.public_trace left right
    ⟨here,sameSP,by
      intro r hr
      change r ∈ ([0,1,30] : List (BitVec 5)) at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact src
      · exact dst
      · exact h.regs.link.trans j.regs.link.symm⟩
  rw [← sameTrace] at right
  exact ⟨_,by rw [left.event_count];decide +kernel,left,right,h.negResult p g,j.negResult q k⟩

#print axioms negOrigin
#print axioms Launched.negResult
#print axioms neg_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
