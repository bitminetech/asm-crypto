import Proofs.KzgTrustedSetupOfBytes.RISCVStart
import Proofs.KzgTrustedSetupOfBytes.RISCVJourney

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Included)
variable {sc : BorrowScope}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


theorem AtCall.invoke (p : Setup l base sc a) (q : Setup l base sc b) (pub : Same a b) (sz : Sized v)
    (h : AtCall l base a s c i) (g : AtCall l base b t c i) :
    ∃ (e : List (List Access)) (u v₂ : CPU), e.length ≤ 1 + decodeBound ∧
      Journey base sc s e u ∧ Journey base sc t e v₂ ∧
      Back l base a u c i ∧ Back l base b v₂ c i ∧ u.reg 10 = v₂.reg 10 := by
  obtain ⟨d,nd,x,y⟩ := AtCall.dispatch p q pub h g
  have j := h.land p.entry
  have k := g.land q.entry
  by_cases width : c.width = 48
  · obtain ⟨⟨sa⟩,inca⟩ := p.first sz width h j
    obtain ⟨⟨sb⟩,incb⟩ := q.first sz width g k
    obtain ⟨e,u,v₂,n,ra,rb,f,r,same⟩ :=
      G1.pair p.entry q.entry pub.sp sz width h g j k sa sb
    refine ⟨d ++ e,u,v₂,?_,.append (.wrapper x) (.first c width inca ra),
      .append (.wrapper y) (.first c width incb rb),f,r,same⟩
    rw [List.length_append,nd]
    exact Nat.add_le_add_left (n.trans (Nat.le_max_left _ _)) 1
  · have wide : c.width = 96 := by cases c <;> first | rfl | exact (width rfl).elim
    obtain ⟨⟨sa⟩,inca⟩ := p.second sz wide h j
    obtain ⟨⟨sb⟩,incb⟩ := q.second sz wide g k
    obtain ⟨e,u,v₂,n,ra,rb,f,r,same⟩ :=
      G2.pair p.entry q.entry pub.sp sz wide h g j k sa sb
    refine ⟨d ++ e,u,v₂,?_,.append (.wrapper x) (.second c wide inca ra),
      .append (.wrapper y) (.second c wide incb rb),f,r,same⟩
    rw [List.length_append,nd]
    exact Nat.add_le_add_left (n.trans (Nat.le_max_right _ _)) 1

def stepBound : Nat := 94 + (1 + decodeBound) + 5

theorem Loop.step_pair (p : Setup l base sc a) (q : Setup l base sc b) (pub : Same a b) (sz : Sized v)
    (h : Loop l base a s c i.val) (g : Loop l base b t c i.val) :
    ∃ (e : List (List Access)) (u v₂ : CPU), e.length ≤ stepBound ∧
      Journey base sc s e u ∧ Journey base sc t e v₂ ∧
      ((Ready l base .invalid a u ∧ Ready l base .invalid b v₂) ∨
       (Loop l base a u c (i.val+1) ∧ Loop l base b v₂ c (i.val+1))) := by
  obtain ⟨d,_,_,nd,x,y,j,k⟩ := Loop.arguments_pair (i := i) p.entry q.entry h g
  obtain ⟨e,_,_,ne,rx,ry,backA,backB,same⟩ := AtCall.invoke p q pub sz j k
  obtain ⟨f,u,v₂,nf,tx,ty,last⟩ := Back.resume p.entry q.entry backA backB same
  refine ⟨(d ++ e) ++ f,u,v₂,?_,.append (.append (.wrapper x) rx) (.wrapper tx),
    .append (.append (.wrapper y) ry) (.wrapper ty),last⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add nd ne) nf

#print axioms AtCall.invoke
#print axioms Loop.step_pair

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
