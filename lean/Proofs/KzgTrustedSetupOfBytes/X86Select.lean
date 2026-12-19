import Proofs.KzgTrustedSetupOfBytes.X86Arrange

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

open Wrapper (arguments)

open Wrapper (arithmeticFamily)

theorem Loop.index_pair (p : Entry l base fast auth a) (q : Entry l base fast right b) (valid : canonical (base+89#64) = true)
    (h : Loop l base a s c i.val) (j : Loop l base b t c i.val) :
    ∃ (e : List Event) (u w : Cpu), e.length ≤ 88 ∧ LinkedReplay (arithmeticFamily fast base) auth s e u ∧ LinkedReplay (arithmeticFamily fast base) right t e w ∧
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
    obtain ⟨u,left,atx,x,outx⟩ := Wrapper.reverse_run s h.progress.regs.live ps
      (i := i) h.cursor.count valid (p.image _ h.progress.effect) p.code
    obtain ⟨w,right,aty,y,outy⟩ := Wrapper.reverse_run t j.progress.regs.live pt
      (i := i) j.cursor.count valid (q.image _ j.progress.effect) q.code

    have a1 := reverse_preserves x
    have a2 := reverse_preserves y
    refine ⟨_,u,w,?_,left,right,
      ⟨atx,h.progress.keep a1.toSteady,h.cursor.keep a1,fun _ => outx⟩,
      ⟨aty,j.progress.keep a2.toSteady,j.cursor.keep a2,fun _ => outy⟩⟩
    rw [List.length_append,Wrapper.rev_length]
    rw [Wrapper.log_length]
    decide

theorem Loop.arguments_pair (p : Entry l base fast auth a) (q : Entry l base fast right b) (valid : canonical (base+89#64) = true)
    (h : Loop l base a s c i.val) (j : Loop l base b t c i.val) :
    ∃ (e : List Event) (u w : Cpu), e.length ≤ 94 ∧ LinkedReplay (arithmeticFamily fast base) auth s e u ∧ LinkedReplay (arithmeticFamily fast base) right t e w ∧
      AtCall l base a u c i ∧ AtCall l base b w c i := by
  obtain ⟨e,u,w,n,x,y,f,g⟩ := index_pair (i := i) p q valid h j
  obtain ⟨d,m,l1,l2⟩ := Indexed.pair p q f g
  refine ⟨_,_,_,?_,x.append l1,y.append l2,f.arrive,g.arrive⟩
  rw [List.length_append]
  omega

#print axioms Loop.index_pair
#print axioms Loop.arguments_pair

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
