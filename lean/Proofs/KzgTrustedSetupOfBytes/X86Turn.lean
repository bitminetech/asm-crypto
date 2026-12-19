import Proofs.KzgTrustedSetupOfBytes.X86Start
import Proofs.KzgTrustedSetupOfBytes.X86Journey

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (target arithmeticFamily)

theorem AtCall.invoke (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) (sz : Sized v)
    (h : AtCall l base a s c i) (g : AtCall l base b t c i) :
    ∃ (e : List Event) (u v₂ : Cpu), e.length ≤ 1 + decodeBound fast ∧
      Journey base fast auth s e u ∧ Journey base fast right t e v₂ ∧
      Back l base a u c i ∧ Back l base b v₂ c i ∧ u.regs.get .rax = v₂.regs.get .rax := by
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

def stepBound (fast : Bool) : Nat := 94 + (1 + decodeBound fast) + 5

theorem Loop.step_pair (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) (sz : Sized v)
    (h : Loop l base a s c i.val) (g : Loop l base b t c i.val) :
    ∃ (e : List Event) (u v₂ : Cpu), e.length ≤ stepBound fast ∧
      Journey base fast auth s e u ∧ Journey base fast right t e v₂ ∧
      ((Ready l base .invalid a u ∧ Ready l base .invalid b v₂) ∨
       (Loop l base a u c (i.val+1) ∧ Loop l base b v₂ c (i.val+1))) := by
  obtain ⟨d,_,_,nd,x,y,j,k⟩ := Loop.arguments_pair (i := i) p.entry q.entry p.reverse h g
  obtain ⟨e,_,_,ne,rx,ry,backA,backB,same⟩ := AtCall.invoke p q pub sz j k
  obtain ⟨f,u,v₂,nf,tx,ty,last⟩ := Back.resume p.entry q.entry backA backB same (p.loop c)
  refine ⟨(d ++ e) ++ f,u,v₂,?_,.append (.append (.arithmetic x) rx) (.wrapper tx),
    .append (.append (.arithmetic y) ry) (.wrapper ty),last⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add nd ne) nf

#print axioms AtCall.invoke
#print axioms Loop.step_pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
