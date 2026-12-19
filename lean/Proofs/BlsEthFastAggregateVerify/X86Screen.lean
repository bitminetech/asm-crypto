import Proofs.BlsEthFastAggregateVerify.X86CountReplay
import Proofs.BlsEthFastAggregateVerify.X86Begin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked

structure Through (s t : Cpu) : Prop where
  key : t.regs.get .rdi = s.regs.get .rdi
  message : t.regs.get .rsi = s.regs.get .rsi
  signature : t.regs.get .rdx = s.regs.get .rdx
  work : t.regs.get .rcx = s.regs.get .rcx
  output : t.regs.get .r8 = s.regs.get .r8
  stack : t.regs.get .rsp = s.regs.get .rsp

theorem through_gate (a : Cpu) : Through (start a) (checked a) := by
  unfold checked
  generalize start a = u
  constructor <;> simp (config := {decide := true}) [afterGate,Regs.get_set_ne]

theorem Entry.checked_regs (p : Entry l msg dst base fast auth a) :
    EntryRegs l msg (checked a).rip (checked a) := by
  have h := through_gate a
  exact ⟨rfl,h.key.trans (p.capture.key.trans p.regs.key),
    h.message.trans (p.capture.msg.trans p.regs.message),
    h.signature.trans (p.capture.signature.trans p.regs.signature),
    h.work.trans (p.capture.work.trans p.regs.work),
    h.output.trans (p.capture.output.trans p.regs.output),by unfold checked;exact p.capture.live⟩

theorem Entry.checked_stack (p : Entry l msg dst base fast auth a) :
    (checked a).regs.get .rsp = (stack a).body :=
  (through_gate a).stack.trans p.capture.stack

def screen (a : Cpu) := inspected (checked a)

theorem through_count (a : Cpu) : Through (checked a) (screen a) := by
  unfold screen
  generalize checked a = u
  constructor <;> rfl

theorem Entry.screen_regs (p : Entry l msg dst base fast auth a) :
    EntryRegs l msg (screen a).rip (screen a) := by
  have h := through_count a
  have r := p.checked_regs
  exact ⟨rfl,h.key.trans r.key,h.message.trans r.message,h.signature.trans r.signature,
    h.work.trans r.work,h.output.trans r.output,r.live⟩

theorem Entry.screen_stack (p : Entry l msg dst base fast auth a) :
    (screen a).regs.get .rsp = (stack a).body :=
  (through_count a).stack.trans p.checked_stack

theorem Entry.frame_screen (p : Entry l msg dst base fast auth a) : Frame (stack a) (memory a) (memory (screen a)) :=
  p.frame_checked

theorem Entry.item_count (p : Entry l msg dst base fast auth a) :
    itemCount (checked a) = 0 ↔ l.keys.count = 0 := by
  have h := (p.frame_checked.saved p.inputs p.data).count
  rw [← h,itemCount,p.checked_regs.key,Crypto.X86_64.byteView_read64]
  exact ⟨fun e => congrArg BitVec.toNat e,fun e => BitVec.eq_of_toNat_eq e⟩

theorem Entry.screen_pc (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    (screen a).rip = base + if l.keys.count = 0 then 69#64 else BitVec.ofNat 64 CallSite.core.start := by
  change (checked a).rip + (if itemCount (checked a) = 0 then 36#64 else 7#64) = _
  simp only [p.item_count,p.next_pc fit,BitVec.add_assoc]
  split <;> rfl

theorem Entry.worker_pc (p : Entry l msg dst base fast auth a) (fit : l.verifies) :
    (screen a).rip = base + BitVec.ofNat 64 CallSite.core.start := by
  rw [p.screen_pc fit.1,if_neg fit.2]

theorem Entry.inspect_count (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    LinkedReplay (profileWrapperFamily fast base) auth (checked a) (countLog (checked a)) (screen a) := by

  apply Wrapper.count_linked (p.next_pc fit) p.checked_regs.live (p.image _ (p.frame_checked.effect l)) p.code
  · intro d hit
    simp only [Wrapper.keyRows,List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hit
    subst d
    rw [p.checked_regs.key]
    exact p.countRead
  · rw [p.next_pc fit,BitVec.add_assoc]
    exact (p.code.code 69 (by cases fast <;> decide +kernel)).1

theorem Entry.screen_pair (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (fit : l.fits) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e : List Event, e.length = 13 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a e (screen a) ∧ LinkedReplay (profileWrapperFamily fast base) right b e (screen b) := by
  obtain ⟨e,len,r,t⟩ := p.begin_pair q sp
  have eq : countLog (checked a) = countLog (checked b) := by

    rw [countLog,countLog,p.next_pc fit,q.next_pc fit,p.checked_regs.key,q.checked_regs.key]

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

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
