import Proofs.KzgTrustedSetupOfBytes.RISCVArrange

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
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)

open Wrapper (arguments)

theorem Loop.index_pair (p : Entry l base a) (q : Entry l base b)
    (h : Loop l base a s c i.val) (j : Loop l base b t c i.val) :
    ∃ (e : List (List Access)) (u w : CPU), e.length ≤ 88 ∧ Replay base s e u ∧ Replay base t e w ∧
      Indexed l base a u c i ∧ Indexed l base b w c i := by
  have ps := h.pc_at (i := i)
  have pt := j.pc_at (i := i)
  cases c
  case monomial =>
    exact ⟨[],s,t,by decide,.nil _,.nil _,
      ⟨ps,h.progress,h.cursor,fun h => by cases h⟩,⟨pt,j.progress,j.cursor,fun h => by cases h⟩⟩
  case second =>
    exact ⟨[],s,t,by decide,.nil _,.nil _,
      ⟨ps,h.progress,h.cursor,fun h => by cases h⟩,⟨pt,j.progress,j.cursor,fun h => by cases h⟩⟩
  case lagrange =>
    obtain ⟨u,left,atx,x,outx⟩ := Wrapper.reverse_run s
      ⟨p.image _ h.progress.effect,p.code _ h.progress.effect⟩ ps (i := i) h.cursor.count
    obtain ⟨w,right,aty,y,outy⟩ := Wrapper.reverse_run t
      ⟨q.image _ j.progress.effect,q.code _ j.progress.effect⟩ pt (i := i) j.cursor.count

    have a1 := reverse_preserves x
    have a2 := reverse_preserves y
    refine ⟨_,u,w,?_,left,right,
      ⟨atx,h.progress.keep a1.toSteady,h.cursor.keep a1,fun _ => outx⟩,
      ⟨aty,j.progress.keep a2.toSteady,j.cursor.keep a2,fun _ => outy⟩⟩
    rw [List.length_append,Wrapper.rev_length]
    change 3 + (7*12+1) ≤ 88
    decide

theorem Loop.arguments_pair (p : Entry l base a) (q : Entry l base b)
    (h : Loop l base a s c i.val) (j : Loop l base b t c i.val) :
    ∃ (e : List (List Access)) (u w : CPU), e.length ≤ 94 ∧ Replay base s e u ∧ Replay base t e w ∧
      AtCall l base a u c i ∧ AtCall l base b w c i := by
  obtain ⟨e,u,w,n,x,y,f,g⟩ := index_pair (i := i) p q h j
  obtain ⟨d,m,l1,l2⟩ := Indexed.pair p q f g
  refine ⟨_,_,_,?_,x.append l1,y.append l2,f.arrive,g.arrive⟩
  rw [List.length_append]
  omega

#print axioms Loop.index_pair
#print axioms Loop.arguments_pair

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
