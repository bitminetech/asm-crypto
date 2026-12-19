import Proofs.KzgTrustedSetupOfBytes.ARMArrays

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


def instructionBound : Nat := 22 + arrayBound + 8

theorem Setup.close (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) {u : State × State}
    (last : Stopped l base fast a b .invalid u ∨ Stopped l base fast a b .accepted u) :
    ∃ (e : List InstructionObservation) (x y : State), e.length = 8 ∧
      Journey base u.1 e x ∧ Journey base u.2 e y ∧ Outcome l fast a x ∧ Outcome l fast b y := by
  obtain ⟨route,h⟩ : ∃ route, Stopped l base fast a b route u := by
    rcases last with no | yes
    · exact ⟨.invalid,no⟩
    · exact ⟨.accepted,yes⟩
  obtain ⟨e,n,x,y,r,t⟩ := close_pair p.entry q.entry h.1 h.2 pub.link pub.sp
  exact ⟨e,_,_,n,.wrapper x,.wrapper y,r,t⟩

theorem Setup.serial (p : Setup l base fast a) (q : Setup l base fast b) (pub : Same a b) :
    ∃ (e : List InstructionObservation) (x y : State), e.length ≤ instructionBound ∧
      Journey base a e x ∧ Journey base b e y ∧ Outcome l fast a x ∧ Outcome l fast b y := by
  obtain ⟨d,nd,ha,hb⟩ := p.entry.screen_pair q.entry pub.sp
  by_cases sz : Sized v
  · obtain ⟨e,u,ne,run,last⟩ := p.arrays q pub sz
    obtain ⟨f,x,y,nf,xa,xb,r,t⟩ := p.close q pub last
    refine ⟨(d ++ e) ++ f,x,y,?_,.append (.append (.wrapper ha) run.1) xa,
      .append (.append (.wrapper hb) run.2) xb,r,t⟩
    rw [List.length_append,List.length_append,nf]
    exact Nat.add_le_add_right (Nat.add_le_add nd ne) _
  · have last : Stopped l base fast a b .invalid (screen v a,screen v b) := ⟨p.entry.reject sz,q.entry.reject sz⟩
    obtain ⟨f,x,y,nf,xa,xb,r,t⟩ := p.close q pub (Or.inl last)
    refine ⟨d ++ f,x,y,?_,.append (.wrapper ha) xa,.append (.wrapper hb) xb,r,t⟩
    rw [List.length_append,nf]
    exact Nat.add_le_add_right (nd.trans (Nat.le_add_right _ _)) _

#print axioms Setup.close
#print axioms Setup.serial

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
