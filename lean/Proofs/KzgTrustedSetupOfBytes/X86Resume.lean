import Proofs.KzgTrustedSetupOfBytes.X86After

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
open Wrapper (tested bumped testLog bumpLog test_linked bump_linked)

theorem Back.linked (p : Entry l base fast auth a) (h : Back l base a s c i) :
    LinkedReplay (profileWrapperFamily fast base) auth s (testLog c s) (tested c s) :=
  test_linked c h.pc h.regs.live (p.image _ h.effect) p.code p.failed

theorem Back.pair (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (h : Back l base a s c i) (j : Back l base b t c i) :
    ∃ e : List Event, e.length = 2 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (tested c s) ∧ LinkedReplay (profileWrapperFamily fast base) right t e (tested c t) := by
  have eq : testLog c s = testLog c t := by
    unfold testLog
    rw [h.pc,j.pc]
  exact ⟨_,rfl,h.linked p,by rw [eq];exact j.linked q⟩

theorem Next.linked (p : Entry l base fast auth a) (h : Next l base a s c i) (target : canonical (base + BitVec.ofNat 64 (loopPC c)) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s (bumpLog c s) (bumped c s) :=
  bump_linked c h.pc h.progress.regs.live (p.image _ h.progress.effect) p.code target

theorem Next.pair (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (h : Next l base a s c i) (j : Next l base b t c i) (target : canonical (base + BitVec.ofNat 64 (loopPC c)) = true) :
    ∃ e : List Event, e.length = 3 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (bumped c s) ∧ LinkedReplay (profileWrapperFamily fast base) right t e (bumped c t) := by
  have eq : bumpLog c s = bumpLog c t := by
    unfold bumpLog
    rw [h.pc,j.pc]
  exact ⟨_,rfl,h.linked p target,by rw [eq];exact j.linked q target⟩

theorem Back.resume (p : Entry l base fast auth a) (q : Entry l base fast right b)
    (h : Back l base a s c i) (j : Back l base b t c i)
    (same : s.regs.get .rax = t.regs.get .rax) (target : canonical (base + BitVec.ofNat 64 (loopPC c)) = true) :
    ∃ (e : List Event) (u w : Cpu), e.length ≤ 5 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e u ∧ LinkedReplay (profileWrapperFamily fast base) right t e w ∧
      ((Ready l base .invalid a u ∧ Ready l base .invalid b w) ∨
        (Loop l base a u c (i.val+1) ∧ Loop l base b w c (i.val+1))) := by
  obtain ⟨e,n,left,right⟩ := Back.pair p q h j
  by_cases good : s.regs.get .rax = 0
  · have x := h.passed good
    have y := j.passed (same.symm.trans good)
    obtain ⟨d,m,l1,l2⟩ := Next.pair p q x y target
    refine ⟨_,_,_,?_,left.append l1,right.append l2,.inr ⟨x.advance,y.advance⟩⟩
    rw [List.length_append]
    omega
  · exact ⟨_,_,_,by omega,left,right,.inl ⟨h.failed good,j.failed (fun z => good (same.trans z))⟩⟩

#print axioms Back.linked
#print axioms Back.pair
#print axioms Next.linked
#print axioms Next.pair
#print axioms Back.resume

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
