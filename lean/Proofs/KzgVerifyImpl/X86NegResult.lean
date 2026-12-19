import Proofs.KzgVerifyImpl.X86NegCall
import Proofs.KzgVerifyImpl.NegStep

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

open Crypto.KzgFrNeg.X86_64 (Invocation resultAddr inputAddr)

def negRun (s : Cpu) := Crypto.KzgFrNeg.X86_64.run s

variable {late : Bool}

theorem negOrigin (late : Bool) : origin (negSite late) = negBefore late := by
  cases late <;> rfl

theorem Launched.negResult (p : Entry l arg base fast auth a) (h : Launched l arg fast base a s (negSite late))
    (g : NegSite (negBase fast base) auth s) : At l arg base a (negRun s) (negAfter late) := by
  let c := negCall p h g
  have cpu : c.cpu = s := by rfl
  have eff := Neg.completed c
  rw [cpu] at eff
  obtain ⟨m,pc,rsp,live,regs⟩ := eff
  rw [h.negArgs.1,h.negArgs.2] at m
  have orig := h.data
  rw [negOrigin] at orig
  obtain ⟨tail,d⟩ := negAdvance p.space orig m
  have next : (negRun s).rip = base + BitVec.ofNat 64 ((negSite late).offset + 5) := pc.trans h.regs.link
  have body : (negRun s).regs.get .rsp = (stack a).body := by
    rw [show (negRun s).regs.get .rsp = s.regs.get .rsp + 8#64 from rsp,h.regs.sp]
    exact BitVec.sub_add_cancel _ _
  have active : Active l (stack a) (negRun s) :=
    ⟨body,(regs .rbx (by decide) (by decide)).trans h.regs.setup,
      (regs .rbp (by decide) (by decide)).trans h.regs.area,
      (regs .r12 (by decide) (by decide)).trans h.regs.output,
      (regs .r13 (by decide) (by decide)).trans h.regs.pairs,live⟩
  refine ⟨⟨active,?_,h.trail.trans tail⟩,d⟩
  cases late <;> exact next

def NegPath (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  Crypto.KzgFrNeg.X86_64.Replay Crypto.KzgFrNeg.x86Instructions (negBase fast base) auth s Crypto.KzgFrNeg.X86_64.program e t

theorem neg_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b)
    (h : Launched l arg fast base a s (negSite late)) (j : Launched l arg fast base b t (negSite late))
    (g : NegSite (negBase fast base) auth s) (k : NegSite (negBase fast base) auth t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 64 ∧ NegPath fast base auth s e (negRun s) ∧ NegPath fast base auth t e (negRun t) ∧
      At l arg base a (negRun s) (negAfter late) ∧ At l arg base b (negRun t) (negAfter late) := by
  have sameSP : s.regs.get .rsp = t.regs.get .rsp := by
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
  rw [show (negCall p h g).authority = auth by rfl] at left
  rw [show (negCall q j k).authority = auth by rfl] at right
  have sameTrace := Crypto.KzgFrNeg.X86_64.public_trace left right ⟨here,src,dst,sameSP⟩
    (by cases late <;> exact h.regs.pc)
  rw [← sameTrace] at right
  exact ⟨_,by rw [left.event_count];decide +kernel,left,right,h.negResult p g,j.negResult q k⟩

#print axioms negOrigin
#print axioms Launched.negResult
#print axioms neg_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
