import Proofs.BlsFastAggregateVerifyCached.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open Wrapper (captureEvents headerEvents)

theorem Entry.preflight (p : Entry l msg dst base a) :
    LinkedExecution (imageAt base) a (captureEvents base a.sp ++ headerEvents (start a)) (checked a) := by
  have first : LinkedExecution (imageAt base) a (captureEvents base a.sp) (start a) := by
    unfold start
    exact Wrapper.capture_linked a p.regs.pc p.regs.live
      (p.image a ⟨.refl _,fun _ _ _ _ _ => rfl⟩) p.aligned p.frame p.save
  unfold checked
  exact first.append (Wrapper.header_linked _ p.at_gate (p.capture.live.trans p.regs.live)
    (p.image _ (p.effect.effect l)) p.header)

theorem Entry.begin_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (sp : a.sp = b.sp) :
    ∃ e : List InstructionObservation, e.length = 14 ∧ LinkedExecution (imageAt base) a e (checked a) ∧
      LinkedExecution (imageAt base) b e (checked b) := by
  have pos : (afterGate (start a)).pc = (afterGate (start b)).pc := by
    have eq : (checked a).pc = (checked b).pc := by
      by_cases f : l.fits
      · exact (p.next_pc f).trans (q.next_pc f).symm
      · exact (p.small_pc f).trans (q.small_pc f).symm
    unfold checked at eq
    exact eq
  have eq : headerEvents (start a) = headerEvents (start b) := by
    rw [headerEvents,headerEvents,pos,p.at_gate,q.at_gate,p.capture.stack,q.capture.stack,sp,
      p.capture.message,q.capture.message,p.regs.message,q.regs.message,
      p.capture.work,q.capture.work,p.regs.work,q.regs.work]
  refine ⟨_,?_,p.preflight,?_⟩
  · rw [List.length_append]
    rfl
  · rw [eq,sp]
    exact q.preflight

#print axioms Entry.preflight
#print axioms Entry.begin_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
