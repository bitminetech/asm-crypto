import Proofs.KzgVerifyImpl.X86Generators
import Proofs.KzgVerifyImpl.X86Close
import Proofs.KzgVerifyImpl.Push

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

structure Launched (l : Layout) (arg : Input) (fast : Bool) (base : Val) (a u : Cpu) (site : CallSite) : Prop where
  regs : Landing l (stack a) fast base site u
  trail : Trail l (stack a) (memory (start a)) (memory u)
  data : Data l (memory u) arg (origin site)

variable {site : CallSite}

theorem Launched.effect (p : Entry l arg base fast auth a) (h : Launched l arg fast base a s site) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

theorem At.before (h : At l arg base a s (origin site)) : Progress l base a s site.start :=
  (origins site) ▸ h.path

theorem At.launch (p : Entry l arg base fast auth a) (h : At l arg base a s (origin site)) :
    Launched l arg fast base a (entered fast site s) site := by
  have r := h.before

  have e := entered_effect site r.pc r.regs.live (p.targets site)
  have pos : s.regs.get .rsp - 8#64 = (stack a).child := by rw [r.regs.stack];rfl
  have changed : memory (entered fast site s) =
      (memory s).write64 (stack a).child (base + BitVec.ofNat 64 (site.offset + 5)) := by
    unfold memory
    rw [e.memory,Crypto.X86_64.byteView_write64,pos]
  have f : ∀ u, ¬(stack a).returnSlot.Contains u →
      (memory (entered fast site s)).cells u = (memory s).cells u := by
    rw [changed]
    exact BlsPairingCheck.outside_store _ _ (return_valid p.space.room)
  have ac : Crypto.BlsHashToG2Point.Retained (memory s) (memory (entered fast site s)) := by
    rw [changed];exact .store _ _ _
  obtain ⟨u,d⟩ := link_data p.space ac f _ h.data
  exact ⟨r.regs.invoke fast site r.pc (p.targets site),r.trail.trans u,d⟩

theorem launch_pair (p : Entry l arg base fast auth a) (q : Entry l arg base fast auth b) (site : CallSite)
    (h : At l arg base a s (origin site)) (j : At l arg base b t (origin site)) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 7 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (entered fast site s) ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (entered fast site t) := by
  have x := h.before
  have y := j.before
  have i := p.image _ (x.effect p)
  have o := q.image _ (y.effect q)
  have eq : s.regs.get .rsp = t.regs.get .rsp := by
    rw [x.regs.stack,y.regs.stack];simp only [stack,Stack.body,same]
  have left : LinkAccess auth s := by unfold LinkAccess; rw [x.regs.stack];exact p.push
  have right : LinkAccess auth t := by unfold LinkAccess; rw [y.regs.stack];exact q.push
  obtain ⟨_,u,v,n⟩ := invoke_paired site x.pc y.pc x.regs.live y.regs.live eq i o p.code q.code
    (left.invoke site x.pc x.regs.live p.code) (right.invoke site y.pc y.regs.live q.code)
  exact ⟨_,Nat.le_trans n (by decide),u,v⟩

#print axioms origins
#print axioms Launched.effect
#print axioms At.before
#print axioms At.launch
#print axioms launch_pair

end Crypto.Kzg.VerifyImpl.X86_64.Stages
