import Proofs.BlsEthFastAggregateVerify.ARMCountReplay
import Proofs.BlsEthFastAggregateVerify.ARMBegin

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

def screen (a : State) := inspected (checked a)

theorem through_count (a : State) : Through (checked a) (screen a) := by
  unfold screen
  generalize checked a = u
  constructor <;> rfl

theorem Entry.screen_regs (p : Entry l msg dst base a) :
    EntryRegs l msg (screen a).pc (screen a) := by
  have h := through_count a
  have r := p.checked_regs
  exact ⟨rfl,h.key.trans r.key,h.message.trans r.message,h.signature.trans r.signature,
    h.work.trans r.work,h.output.trans r.output,r.live⟩

theorem Entry.screen_stack (p : Entry l msg dst base a) :
    (screen a).sp = (stack a).body :=
  (through_count a).stack.trans p.checked_stack

theorem Entry.frame_screen (p : Entry l msg dst base a) : Frame (stack a) (memory a) (memory (screen a)) :=
  p.frame_checked

theorem Entry.item_count (p : Entry l msg dst base a) :
    itemCount (checked a) = 0 ↔ l.keys.count = 0 := by
  have h := (p.frame_checked.saved p.inputs p.data).count
  rw [← h,itemCount,p.checked_regs.key]
  exact ⟨fun e => congrArg BitVec.toNat e,fun e => BitVec.eq_of_toNat_eq e⟩

theorem Entry.screen_pc (p : Entry l msg dst base a) (fit : l.fits) :
    (screen a).pc = base + if l.keys.count = 0 then 100#64 else BitVec.ofNat 64 CallSite.core.start := by
  change (checked a).pc + (if itemCount (checked a) = 0 then 48#64 else 8#64) = _
  simp only [p.item_count,p.next_pc fit,BitVec.add_assoc]
  split <;> rfl

theorem Entry.worker_pc (p : Entry l msg dst base a) (fit : l.verifies) :
    (screen a).pc = base + BitVec.ofNat 64 CallSite.core.start := by
  rw [p.screen_pc fit.1,if_neg fit.2]

theorem Entry.inspect_count (p : Entry l msg dst base a) (fit : l.fits) :
    LinkedExecution (imageAt base) (checked a) (countLog (checked a)) (screen a) := by

  apply Wrapper.count_linked _ (p.next_pc fit) p.checked_regs.live (p.image _ (p.frame_checked.effect l))
  rw [p.checked_regs.key]
  exact p.frame_checked.access.reads _ _ p.countRead

theorem Entry.screen_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (sp : a.sp = b.sp) :
    ∃ e : List InstructionObservation, e.length = 15 ∧
      LinkedExecution (imageAt base) a e (screen a) ∧ LinkedExecution (imageAt base) b e (screen b) := by
  obtain ⟨e,len,r,t⟩ := p.begin_pair q sp
  have eq : countLog (checked a) = countLog (checked b) := by

    have pc : (inspected (checked a)).pc = (inspected (checked b)).pc :=
      (p.screen_pc fit).trans (q.screen_pc fit).symm
    have st : stack a = stack b := by rw [stack,stack,sp]
    rw [countLog,countLog,pc,p.next_pc fit,q.next_pc fit,p.checked_stack,q.checked_stack,st,
      p.checked_regs.key,q.checked_regs.key]

  exact ⟨_,by rw [List.length_append,len];rfl,r.append (p.inspect_count fit),
    t.append (by rw [eq];exact q.inspect_count fit)⟩

#print axioms through_gate
#print axioms Entry.checked_regs
#print axioms Entry.checked_stack
#print axioms through_count
#print axioms Entry.screen_regs
#print axioms Entry.screen_stack
#print axioms Entry.frame_screen
#print axioms Entry.item_count
#print axioms Entry.screen_pc
#print axioms Entry.worker_pc
#print axioms Entry.inspect_count
#print axioms Entry.screen_pair

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
