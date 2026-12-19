import Proofs.BlsFastVerify.ARMPath
import Proofs.BlsFastVerify.ARMRelease
import Proofs.BlsCoreVerify.ARMExit

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}
open BlsCoreVerify.ARM64.Stages (Fixed)
variable {fast : Bool}
open Crypto.BlsCoreVerify (wire publicKey)
set_option backward.isDefEq.respectTransparency true

theorem Progress.effect {off : Nat} (h : Progress l msg base a s off)
    (p : Entry l msg dst base a) :
    Effect l (stack a) (memory a) (memory s) :=
  p.effect.trans h.trail.toEffect

theorem Finished.restore (p : Entry l msg dst base a) (h : Finished l msg base a s)
    (fixed : Fixed fast a s) : Exit fast a s :=
  ⟨spill_valid p.inputs.room,h.active.stack,spill_kept p.inputs.room p.capture h.trail,
    p.aligned,h.active.live,fun i => (h.toProgress.effect p).access.reads _ _ (p.read i),
    fixed.platform,fixed.vectors,fixed.scalar,fixed.fpsr,fixed.threadPointer⟩

structure Outcome (l : Layout) (fast : Bool) (a s : State) : Prop where
  abi : BlsXmd.ARM64.ProfileABI fast a s
  pc : s.pc = a.readReg64 .lr
  live : s.status = .Running
  result : Answer l (stack a) (memory a) (memory s)
  effect : Effect l (stack a) (memory a) (memory s)

theorem Finished.outcome (p : Entry l msg dst base a) (h : Finished l msg base a s)
    (z : Exit fast a s) : Outcome l fast a (returned s) := by
  have eq : memory (returned s) = memory s := by
    unfold memory
    rw [release_frame,z.unwind.memory]
    rfl
  refine ⟨z.abi,?_,?_,by rw [eq];exact h.answer,by rw [eq];exact h.toProgress.effect p⟩
  · rw [release_frame,z.unwind.pc]
  · rw [release_frame,z.unwind.live]

#print axioms Progress.effect
#print axioms Finished.restore
#print axioms Finished.outcome

end Crypto.BlsFastVerify.ARM64.Stages
