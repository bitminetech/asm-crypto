import Proofs.KzgTrustedSetupOfBytes.RISCVAfter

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
open Wrapper (tested bumped testLog bumpLog test_linked bump_linked)

theorem Back.linked (p : Entry l base a) (h : Back l base a s c i) :
    Replay base s (testLog s) (tested c s) :=
  test_linked c s h.pc (p.image _ h.effect) (p.code _ h.effect)

theorem Back.pair (p : Entry l base a) (q : Entry l base b)
    (h : Back l base a s c i) (j : Back l base b t c i) :
    ∃ e : List (List Access), e.length = 1 ∧
      Replay base s e (tested c s) ∧ Replay base t e (tested c t) := by
  have eq : testLog s = testLog t := by
    unfold testLog
    rw [h.pc,j.pc]
  exact ⟨_,rfl,h.linked p,by rw [eq];exact j.linked q⟩

theorem Next.linked (p : Entry l base a) (h : Next l base a s c i) :
    Replay base s (bumpLog c s) (bumped c s) :=
  bump_linked c s h.pc (p.image _ h.progress.effect) (p.code _ h.progress.effect)

theorem Next.pair (p : Entry l base a) (q : Entry l base b)
    (h : Next l base a s c i) (j : Next l base b t c i) :
    ∃ e : List (List Access), e.length = 3 ∧
      Replay base s e (bumped c s) ∧ Replay base t e (bumped c t) := by
  have eq : bumpLog c s = bumpLog c t := by
    unfold bumpLog
    rw [h.pc,j.pc]
  exact ⟨_,by cases c <;> rfl,h.linked p,by rw [eq];exact j.linked q⟩

theorem Back.resume (p : Entry l base a) (q : Entry l base b)
    (h : Back l base a s c i) (j : Back l base b t c i)
    (same : s.reg 10 = t.reg 10) :
    ∃ (e : List (List Access)) (u w : CPU), e.length ≤ 5 ∧ Replay base s e u ∧ Replay base t e w ∧
      ((Ready l base .invalid a u ∧ Ready l base .invalid b w) ∨
        (Loop l base a u c (i.val+1) ∧ Loop l base b w c (i.val+1))) := by
  obtain ⟨e,n,left,right⟩ := Back.pair p q h j
  by_cases good : s.reg 10 = 0
  · have x := h.passed good
    have y := j.passed (same.symm.trans good)
    obtain ⟨d,m,l1,l2⟩ := Next.pair p q x y
    refine ⟨_,_,_,?_,left.append l1,right.append l2,.inr ⟨x.advance,y.advance⟩⟩
    rw [List.length_append]
    omega
  · exact ⟨_,_,_,by omega,left,right,.inl ⟨h.failed good,j.failed (fun z => good (same.trans z))⟩⟩

#print axioms Back.linked
#print axioms Back.pair
#print axioms Next.linked
#print axioms Next.pair
#print axioms Back.resume

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
