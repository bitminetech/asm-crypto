import Proofs.BlsFastAggregateVerify.X86Begin

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerify.X86_64.Stages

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
open Crypto.BlsFastAggregateVerify.Image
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

def launch (fast : Bool) (a : Cpu) := entered fast .core (checked a)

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


theorem Entry.access (p : Entry l msg dst base fast auth a) (fit : l.fits) :
    CanInvoke fast .core auth (checked a) := by
  apply LinkAccess.invoke .core _ (p.next_pc fit) p.checked_regs.live p.code
  rw [LinkAccess,p.checked_stack]
  exact p.push

theorem Entry.prefix (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (fit : l.fits) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e : List Event, e.length = 13 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a e (launch fast a) ∧
      LinkedReplay (profileWrapperFamily fast base) right b e (launch fast b) := by
  obtain ⟨_,len,r,t⟩ := p.begin_pair q sp
  have st : stack a = stack b := by rw [stack,stack,sp]
  obtain ⟨_,h,g,n⟩ := invoke_paired .core (p.next_pc fit) (q.next_pc fit) p.checked_regs.live q.checked_regs.live
    (by rw [p.checked_stack,q.checked_stack,st]) (p.image _ (p.frame_checked.effect l))
    (q.image _ (q.frame_checked.effect l)) p.code q.code (p.access fit) (q.access fit)
  exact ⟨_,by rw [List.length_append,len,n],r.append h,t.append g⟩

#print axioms through_gate
#print axioms Entry.checked_regs
#print axioms Entry.checked_stack
#print axioms Entry.access
#print axioms Entry.prefix

end Crypto.BlsFastAggregateVerify.X86_64.Stages
