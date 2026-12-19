import Proofs.BlsFastVerify.X86Send

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
variable {auth : Crypto.Baseline.Authority}

theorem close_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast auth b)
    (h : Finished l msg base a s) (j : Finished l msg base b t)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 8 ∧
      LinkedReplay (profileWrapperFamily fast base) auth s e (execute finish s) ∧ LinkedReplay (profileWrapperFamily fast base) auth t e (execute finish t) ∧
      Outcome l a (execute finish s) ∧ Outcome l b (execute finish t) := by
  have x := h.restore p
  have y := j.restore q
  have i := h.toProgress.effect p
  have k := j.toProgress.effect q
  have eq : s.regs.get .rsp = t.regs.get .rsp := by
    rw [h.active.stack,j.active.stack]
    simp only [stack,Stack.body,same]
  obtain ⟨e,left,right,n⟩ := Wrapper.profile_return_paired fast s t h.pc j.pc (p.image _ i)
    (q.image _ k) p.code q.code x.live y.live x.canonical y.canonical eq
    (Wrapper.return_grants _ _ x.live (by rw [h.active.stack];exact p.restore))
    (Wrapper.return_grants _ _ y.live (by rw [j.active.stack];exact q.restore))
  exact ⟨e,n,left,right,h.outcome p x,j.outcome q y⟩

#print axioms close_pair

end Crypto.BlsFastVerify.X86_64.Stages
