import Proofs.KzgTrustedSetupOfBytes.X86Arrays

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

def instructionBound (fast : Bool) : Nat := 17 + arrayBound fast + 9

theorem Setup.close (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) {u : Cpu × Cpu}
    (last : Stopped l base a b .invalid u ∨ Stopped l base a b .accepted u) :
    ∃ (e : List Event) (x y : Cpu), e.length = 9 ∧
      Journey base fast auth u.1 e x ∧ Journey base fast right u.2 e y ∧ Outcome l a x ∧ Outcome l b y := by
  obtain ⟨route,h⟩ : ∃ route, Stopped l base a b route u := by
    rcases last with no | yes
    · exact ⟨.invalid,no⟩
    · exact ⟨.accepted,yes⟩
  obtain ⟨e,n,x,y,r,t⟩ := close_pair p.entry q.entry h.1 h.2 pub.sp
  exact ⟨e,_,_,n,.wrapper x,.wrapper y,r,t⟩

theorem Setup.serial (p : Setup l base fast auth a) (q : Setup l base fast right b) (pub : Same a b) :
    ∃ (e : List Event) (x y : Cpu), e.length ≤ instructionBound fast ∧
      Journey base fast auth a e x ∧ Journey base fast right b e y ∧ Outcome l a x ∧ Outcome l b y := by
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

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
