import Proofs.KzgVerifyImpl.ARMGenerators
import Proofs.KzgVerifyImpl.ARMClose
import Proofs.KzgVerifyImpl.Push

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

def origin : CallSite → Phase
  | .negY => .start
  | .canonY => .negY
  | .mulP => .genP
  | .addP => .mulP
  | .negH => .genH
  | .negZ => .copy
  | .canonZ => .negZ
  | .mulQ => .genQ
  | .addQ => .mulQ
  | .pairing => .count

theorem origins (site : CallSite) : offset (origin site) = site.start := by
  cases site <;> rfl

structure Launched (l : Layout) (arg : Input) (base : Address) (a u : State) (site : CallSite) : Prop where
  regs : Landing l (stack a) base site u
  trail : Trail l (stack a) (memory (start a)) (memory u)
  data : Data l (memory u) arg (origin site)

variable {site : CallSite}

theorem Launched.effect (p : Entry l arg base a) (h : Launched l arg base a s site) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

theorem At.before (h : At l arg base a s (origin site)) : Progress l base a s site.start :=
  (origins site) ▸ h.path

theorem At.launch (_p : Entry l arg base a) (h : At l arg base a s (origin site)) :
    Launched l arg base a (entered site s) site := by
  have r := h.before
  have e := entered_effect site base s r.pc
  have saved : memory (entered site s) = memory s := e.memory
  refine ⟨r.regs.invoke site r.pc,?_,?_⟩
  · rw [saved]; exact r.trail
  · rw [saved]; exact h.data

theorem launch_pair (p : Entry l arg base a) (q : Entry l arg base b) (site : CallSite)
    (h : At l arg base a s (origin site)) (j : At l arg base b t (origin site)) (same : a.sp = b.sp) :
    ∃ e, List.length e ≤ 7 ∧ LinkedExecution (imageAt base) s e (entered site s) ∧ LinkedExecution (imageAt base) t e (entered site t) := by
  have x := h.before
  have y := j.before
  have i := p.image _ (x.effect p)
  have o := q.image _ (y.effect q)
  have eq : s.sp = t.sp := by
    rw [x.regs.stack,y.regs.stack];simp only [stack,Stack.body,same]
  obtain ⟨_,n,u,v⟩ := invoke_paired site x.pc y.pc x.regs.live y.regs.live eq i o
  exact ⟨_,Nat.le_trans n (by decide),u,v⟩

#print axioms origins
#print axioms Launched.effect
#print axioms At.before
#print axioms At.launch
#print axioms launch_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
