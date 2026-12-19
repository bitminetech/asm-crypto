import Proofs.BlsFastVerify.X86Path
import Proofs.BlsFastVerify.X86Release
import Proofs.BlsCoreVerify.X86Exit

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
variable {auth : Crypto.Baseline.Authority}
open Crypto.BlsCoreVerify (wire publicKey)
set_option backward.isDefEq.respectTransparency true

theorem Progress.effect {off : Nat} (h : Progress l msg base a s off)
    (p : Entry l msg dst base fast auth a) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

theorem Finished.restore (p : Entry l msg dst base fast auth a) (h : Finished l msg base a s) : Exit a s := by
  refine ⟨spill_valid p.inputs.room,h.active.stack,spill_kept p.inputs.room p.capture h.trail,
    h.active.live,?_,p.link.target⟩
  have kept := (h.toProgress.effect p).keep (r := linkSlot a)
    ⟨p.link.valid,p.link.stackAway,p.link.work,p.link.out⟩
  have v := BlsPairingCheck.keep_word kept p.link.valid
  unfold memory at v
  rw [← Crypto.X86_64.byteView_read64,← Crypto.X86_64.byteView_read64] at v
  exact v

structure Outcome (l : Layout) (a s : Cpu) : Prop where
  abi : BlsXmd.X86_64.Returned a s
  result : Answer l (stack a) (memory a) (memory s)
  effect : Effect l (stack a) (memory a) (memory s)

theorem Finished.outcome (p : Entry l msg dst base fast auth a) (h : Finished l msg base a s)
    (z : Exit a s) : Outcome l a (execute finish s) := by
  have eq : memory (execute finish s) = memory s := by
    unfold memory
    rw [(return_effect s z.live z.canonical).2.2.2.1]
  exact ⟨z.abi,by rw [eq];exact h.answer,by rw [eq];exact h.toProgress.effect p⟩

#print axioms Progress.effect
#print axioms Finished.restore
#print axioms Finished.outcome

end Crypto.BlsFastVerify.X86_64.Stages
