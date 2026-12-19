import Proofs.KzgVerifyImpl.RISCVGenerators
import Proofs.KzgVerifyImpl.RISCVClose
import Proofs.KzgVerifyImpl.Push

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

structure Launched (l : Layout) (arg : Input) (base : Addr) (a u : CPU) (site : CallSite) : Prop where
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
    Launched l arg base a (entered site base s) site := by
  have r := h.before
  have e := entered_effect site base s
  have saved : memory (entered site base s) = memory s := e.memory
  refine ⟨r.regs.invoke site (fun eq => h.pool (by rw [eq];rfl)),?_,?_⟩
  · rw [saved]; exact r.trail
  · rw [saved]; exact h.data

theorem launch_pair (p : Entry l arg base a) (q : Entry l arg base b) (site : CallSite)
    (h : At l arg base a s (origin site)) (j : At l arg base b t (origin site)) (_same : a.reg 2#5 = b.reg 2#5) :
    ∃ e, List.length e ≤ 7 ∧ Replay base s e (entered site base s) ∧ Replay base t e (entered site base t) := by
  have x := h.before
  have y := j.before
  have i := p.image _ (x.effect p)
  have o := q.image _ (y.effect q)
  exact invoke_paired site s t x.pc y.pc i o (p.code _ (x.effect p)) (q.code _ (y.effect q))

#print axioms origins
#print axioms Launched.effect
#print axioms At.before
#print axioms At.launch
#print axioms launch_pair

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
