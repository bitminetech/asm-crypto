import Proofs.BlsEthFastAggregateVerify.RISCVCountReplay
import Proofs.BlsEthFastAggregateVerify.RISCVBegin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : CPU}

attribute [local irreducible] start checked

structure Through (s t : CPU) : Prop where
  key : t.reg 10#5 = s.reg 10#5
  message : t.reg 11#5 = s.reg 11#5
  signature : t.reg 12#5 = s.reg 12#5
  work : t.reg 13#5 = s.reg 13#5
  output : t.reg 14#5 = s.reg 14#5
  stack : t.reg 2#5 = s.reg 2#5

theorem through_gate (a : CPU) : Through (start a) (checked a) := by
  unfold checked
  generalize start a = u
  constructor <;> simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.checked_regs (p : Entry l msg dst base a) :
    EntryRegs l msg (checked a).pc (checked a) := by
  have h := through_gate a
  exact ⟨rfl,h.key.trans (p.capture.key.trans p.regs.key),
    h.message.trans (p.capture.msg.trans p.regs.message),
    h.signature.trans (p.capture.signature.trans p.regs.signature),
    h.work.trans (p.capture.work.trans p.regs.work),
    h.output.trans (p.capture.output.trans p.regs.output)⟩

theorem Entry.checked_stack (p : Entry l msg dst base a) :
    (checked a).reg 2#5 = (stack a).body :=
  (through_gate a).stack.trans p.capture.stack

def screen (a : CPU) := inspected (checked a)

theorem through_count (a : CPU) : Through (checked a) (screen a) := by
  unfold screen
  generalize checked a = u
  constructor <;> simp (config := {decide := true}) [inspected,CPU.reg,CPU.put]

theorem Entry.screen_regs (p : Entry l msg dst base a) :
    EntryRegs l msg (screen a).pc (screen a) := by
  have h := through_count a
  have r := p.checked_regs
  exact ⟨rfl,h.key.trans r.key,h.message.trans r.message,h.signature.trans r.signature,
    h.work.trans r.work,h.output.trans r.output⟩

theorem Entry.screen_stack (p : Entry l msg dst base a) :
    (screen a).reg 2#5 = (stack a).body :=
  (through_count a).stack.trans p.checked_stack

theorem Entry.frame_screen (p : Entry l msg dst base a) : Frame (stack a) (memory a) (memory (screen a)) :=
  p.frame_checked

theorem Entry.key_at_check (p : Entry l msg dst base a) :
    (checked a).reg 10 = l.key := p.checked_regs.key

theorem Entry.item_count (p : Entry l msg dst base a) :
    itemCount (checked a) = 0 ↔ l.keys.count = 0 := by
  have h := (p.frame_checked.saved p.inputs p.data).count
  rw [← h,itemCount,p.key_at_check]
  exact ⟨fun e => congrArg BitVec.toNat e,fun e => BitVec.eq_of_toNat_eq e⟩

theorem Entry.screen_pc (p : Entry l msg dst base a) (fit : l.fits) :
    (screen a).pc = base + if l.keys.count = 0 then 90#64 else BitVec.ofNat 64 CallSite.core.start := by
  change (checked a).pc + (if itemCount (checked a) = 0 then 46#64 else 8#64) = _
  simp only [p.item_count,p.next_pc fit,BitVec.add_assoc]
  split <;> rfl

theorem Entry.worker_pc (p : Entry l msg dst base a) (fit : l.verifies) :
    (screen a).pc = base + BitVec.ofNat 64 CallSite.core.start := by
  rw [p.screen_pc fit.1,if_neg fit.2]

theorem Entry.inspect_count (p : Entry l msg dst base a) (fit : l.fits) :
    Replay base (checked a) (countLog (checked a)) (screen a) := by

  have e := p.frame_checked.effect l
  apply Wrapper.count_linked _ (p.next_pc fit) (p.image _ e) (p.code _ e)
  apply Wrapper.count_grants
  rw [p.key_at_check]
  apply retained_access p.frame_checked.access
  exact p.countRead

theorem Entry.screen_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (sp : a.reg 2#5 = b.reg 2#5) :
    ∃ e : List (List Access), e.length = 21 ∧
      Replay base a e (screen a) ∧ Replay base b e (screen b) := by
  obtain ⟨e,len,r,t⟩ := p.begin_pair q sp
  have eq : countLog (checked a) = countLog (checked b) := by

    rw [countLog,countLog,p.next_pc fit,q.next_pc fit,p.key_at_check,q.key_at_check]

  exact ⟨_,by rw [List.length_append,len];rfl,r.append (p.inspect_count fit),
    t.append (by rw [eq];exact q.inspect_count fit)⟩

#print axioms through_gate
#print axioms Entry.checked_regs
#print axioms Entry.checked_stack
#print axioms through_count
#print axioms Entry.screen_regs
#print axioms Entry.screen_stack
#print axioms Entry.frame_screen
#print axioms Entry.key_at_check
#print axioms Entry.item_count
#print axioms Entry.screen_pc
#print axioms Entry.worker_pc
#print axioms Entry.inspect_count
#print axioms Entry.screen_pair

end Crypto.BlsEthFastAggregateVerify.RISCV64.Stages
