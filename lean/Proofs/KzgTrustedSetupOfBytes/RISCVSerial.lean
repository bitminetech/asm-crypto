import Proofs.KzgTrustedSetupOfBytes.RISCVArrays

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


def instructionBound : Nat := 27 + arrayBound + 16

theorem Setup.close (p : Setup l base sc a) (q : Setup l base sc b) (pub : Same a b) {u : CPU × CPU}
    (last : Stopped l base a b .invalid u ∨ Stopped l base a b .accepted u) :
    ∃ (e : List (List Access)) (x y : CPU), e.length = 16 ∧
      Journey base sc u.1 e x ∧ Journey base sc u.2 e y ∧ Outcome l a x ∧ Outcome l b y := by
  obtain ⟨route,h⟩ : ∃ route, Stopped l base a b route u := by
    rcases last with no | yes
    · exact ⟨.invalid,no⟩
    · exact ⟨.accepted,yes⟩
  obtain ⟨e,n,x,y,r,t⟩ := close_pair p.entry q.entry h.1 h.2 pub.sp
  exact ⟨e,_,_,n,.wrapper x,.wrapper y,r,t⟩

theorem Setup.serial (p : Setup l base sc a) (q : Setup l base sc b) (pub : Same a b) :
    ∃ (e : List (List Access)) (x y : CPU), e.length ≤ instructionBound ∧
      Journey base sc a e x ∧ Journey base sc b e y ∧ Outcome l a x ∧ Outcome l b y := by
  obtain ⟨d,nd,ha,hb⟩ := p.entry.screen_pair q.entry pub.sp
  by_cases sz : Sized v
  · obtain ⟨e,u,ne,run,last⟩ := p.arrays q pub sz
    obtain ⟨f,x,y,nf,xa,xb,r,t⟩ := p.close q pub last
    refine ⟨(d ++ e) ++ f,x,y,?_,.append (.append (.wrapper ha) run.1) xa,
      .append (.append (.wrapper hb) run.2) xb,r,t⟩
    rw [List.length_append,List.length_append,nf]
    exact Nat.add_le_add_right (Nat.add_le_add nd ne) _
  · have last : Stopped l base a b .invalid (screen v a,screen v b) := ⟨p.entry.reject sz,q.entry.reject sz⟩
    obtain ⟨f,x,y,nf,xa,xb,r,t⟩ := p.close q pub (Or.inl last)
    refine ⟨d ++ f,x,y,?_,.append (.wrapper ha) xa,.append (.wrapper hb) xb,r,t⟩
    rw [List.length_append,nf]
    exact Nat.add_le_add_right (nd.trans (Nat.le_add_right _ _)) _

#print axioms Setup.close
#print axioms Setup.serial

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
