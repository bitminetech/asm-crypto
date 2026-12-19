import Proofs.BlsEthFastAggregateVerify.ARMScreen

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked screen

def launch (a : State) := entered .core (screen a)

theorem Entry.segment (p : Entry l msg dst base a) (fit : l.verifies) :
    LinkedExecution (imageAt base) (screen a)
      (invokeEventsAt .core base (stack a).body) (launch a) := by
  have e := invoke_segment .core (p.worker_pc fit)
    (p.image _ (p.frame_screen.effect l)) p.screen_regs.live
  rw [invoke_observations _ _ _ (p.worker_pc fit),p.screen_stack] at e
  exact e

theorem Entry.prefix (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.verifies) (sp : a.sp = b.sp) :
    ∃ e : List InstructionObservation, e.length = 17 ∧
      LinkedExecution (imageAt base) a e (launch a) ∧ LinkedExecution (imageAt base) b e (launch b) := by
  obtain ⟨_,len,r,t⟩ := p.screen_pair q fit.1 sp
  have st : stack a = stack b := by rw [stack,stack,sp]
  exact ⟨_,by rw [List.length_append,len,invoke_events_length];rfl,
    r.append (p.segment fit), t.append (by rw [st];exact q.segment fit)⟩

#print axioms Entry.segment
#print axioms Entry.prefix

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
