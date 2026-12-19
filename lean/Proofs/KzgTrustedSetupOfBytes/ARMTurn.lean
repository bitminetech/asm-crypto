import Proofs.KzgTrustedSetupOfBytes.ARMStart
import Proofs.KzgTrustedSetupOfBytes.ARMJourney

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

variable {fast : Bool}
variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


theorem AtCall.invoke (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) (sz : Sized v)
    (h : AtCall l base fast a s c i) (g : AtCall l base fast b t c i) :
    ∃ (e : List InstructionObservation) (u v₂ : State), e.length ≤ 1 + decodeBound ∧
      Journey base s e u ∧ Journey base t e v₂ ∧
      Back l base fast a u c i ∧ Back l base fast b v₂ c i ∧ u.readReg64 .x0 = v₂.readReg64 .x0 := by
  obtain ⟨d,nd,x,y⟩ := AtCall.dispatch p q pub h g
  have j := h.land p.entry
  have k := g.land q.entry
  by_cases width : c.width = 48
  · obtain ⟨sa⟩ := p.first sz width h j
    obtain ⟨sb⟩ := q.first sz width g k
    obtain ⟨e,u,v₂,n,ra,rb,f,r,same⟩ :=
      G1.pair p.entry q.entry pub.sp sz width h g j k sa sb
    refine ⟨d ++ e,u,v₂,?_,.append (.wrapper x) (.first c width ra),
      .append (.wrapper y) (.first c width rb),f,r,same⟩
    rw [List.length_append,nd]
    exact Nat.add_le_add_left (n.trans (Nat.le_max_left _ _)) 1
  · have wide : c.width = 96 := by cases c <;> first | rfl | exact (width rfl).elim
    obtain ⟨sa⟩ := p.second sz wide h j
    obtain ⟨sb⟩ := q.second sz wide g k
    obtain ⟨e,u,v₂,n,ra,rb,f,r,same⟩ :=
      G2.pair p.entry q.entry pub.sp sz wide h g j k sa sb
    refine ⟨d ++ e,u,v₂,?_,.append (.wrapper x) (.second c wide ra),
      .append (.wrapper y) (.second c wide rb),f,r,same⟩
    rw [List.length_append,nd]
    exact Nat.add_le_add_left (n.trans (Nat.le_max_right _ _)) 1

def stepBound : Nat := 94 + (1 + decodeBound) + 5

theorem Loop.step_pair (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) (sz : Sized v)
    (h : Loop l base fast a s c i.val) (g : Loop l base fast b t c i.val) :
    ∃ (e : List InstructionObservation) (u v₂ : State), e.length ≤ stepBound ∧
      Journey base s e u ∧ Journey base t e v₂ ∧
      ((Ready l base fast .invalid a u ∧ Ready l base fast .invalid b v₂) ∨
       (Loop l base fast a u c (i.val+1) ∧ Loop l base fast b v₂ c (i.val+1))) := by
  obtain ⟨d,_,_,nd,x,y,j,k⟩ := Loop.arguments_pair (i := i) p.entry q.entry pub.sp h g
  obtain ⟨e,_,_,ne,rx,ry,backA,backB,same⟩ := AtCall.invoke p q pub sz j k
  obtain ⟨f,u,v₂,nf,tx,ty,last⟩ := Back.resume p.entry q.entry pub.sp backA backB same
  refine ⟨(d ++ e) ++ f,u,v₂,?_,.append (.append (.wrapper x) rx) (.wrapper tx),
    .append (.append (.wrapper y) ry) (.wrapper ty),last⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add nd ne) nf

#print axioms AtCall.invoke
#print axioms Loop.step_pair

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
