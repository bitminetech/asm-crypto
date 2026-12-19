import Proofs.BlsFastAggregateVerify.ARMBegin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerify.ARM64.Stages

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
open Crypto.BlsFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked

structure Through (s t : State) : Prop where
  key : t.readReg64 .x0 = s.readReg64 .x0
  message : t.readReg64 .x1 = s.readReg64 .x1
  signature : t.readReg64 .x2 = s.readReg64 .x2
  work : t.readReg64 .x3 = s.readReg64 .x3
  output : t.readReg64 .x4 = s.readReg64 .x4
  stack : t.sp = s.sp

theorem through_gate (a : State) : Through (start a) (checked a) := by
  unfold checked
  generalize start a = u
  constructor <;> rfl

def launch (a : State) := entered .core (checked a)

theorem Entry.checked_regs (p : Entry l msg dst base a) :
    EntryRegs l msg (checked a).pc (checked a) := by
  have h := through_gate a
  exact ⟨rfl,h.key.trans (p.capture.key.trans p.regs.key),
    h.message.trans (p.capture.msg.trans p.regs.message),
    h.signature.trans (p.capture.signature.trans p.regs.signature),
    h.work.trans (p.capture.work.trans p.regs.work),
    h.output.trans (p.capture.output.trans p.regs.output),by unfold checked;exact p.capture.live.trans p.regs.live⟩

theorem Entry.checked_stack (p : Entry l msg dst base a) :
    (checked a).sp = (stack a).body :=
  (through_gate a).stack.trans p.capture.stack


theorem Entry.segment (p : Entry l msg dst base a) (fit : l.fits) :
    LinkedExecution (imageAt base) (checked a)
      (invokeEventsAt .core base (stack a).body) (launch a) := by
  have e := invoke_segment .core (p.next_pc fit)
    (p.image _ (p.frame_checked.effect l)) p.checked_regs.live
  rw [invoke_observations _ _ _ (p.next_pc fit),p.checked_stack] at e
  exact e

theorem Entry.prefix (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (sp : a.sp = b.sp) :
    ∃ e : List InstructionObservation, e.length = 15 ∧
      LinkedExecution (imageAt base) a e (launch a) ∧ LinkedExecution (imageAt base) b e (launch b) := by
  obtain ⟨_,len,r,t⟩ := p.begin_pair q sp
  have st : stack a = stack b := by rw [stack,stack,sp]
  exact ⟨_,by rw [List.length_append,len,invoke_events_length];rfl,
    r.append (p.segment fit), t.append (by rw [st];exact q.segment fit)⟩

#print axioms through_gate
#print axioms Entry.checked_regs
#print axioms Entry.checked_stack
#print axioms Entry.segment
#print axioms Entry.prefix

end Crypto.BlsFastAggregateVerify.ARM64.Stages
