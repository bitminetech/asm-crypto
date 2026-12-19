import Proofs.BlsEthFastAggregateVerify.X86Screen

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

attribute [local irreducible] start checked screen

def launch (fast : Bool) (a : Cpu) := entered fast .core (screen a)

theorem Entry.access (p : Entry l msg dst base fast auth a) (fit : l.verifies) :
    CanInvoke fast .core auth (screen a) := by
  apply LinkAccess.invoke .core _ (p.worker_pc fit) p.screen_regs.live p.code
  rw [LinkAccess,p.screen_stack]
  exact p.push

theorem Entry.prefix (p : Entry l msg dst base fast auth a) (q : Entry l msg dst base fast right b)
    (fit : l.verifies) (sp : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e : List Event, e.length = 15 ∧
      LinkedReplay (profileWrapperFamily fast base) auth a e (launch fast a) ∧
      LinkedReplay (profileWrapperFamily fast base) right b e (launch fast b) := by
  obtain ⟨_,len,r,t⟩ := p.screen_pair q fit.1 sp
  have st : stack a = stack b := by rw [stack,stack,sp]
  obtain ⟨_,h,g,n⟩ := invoke_paired .core (p.worker_pc fit) (q.worker_pc fit) p.screen_regs.live q.screen_regs.live
    (by rw [p.screen_stack,q.screen_stack,st]) (p.image _ (p.frame_screen.effect l))
    (q.image _ (q.frame_screen.effect l)) p.code q.code (p.access fit) (q.access fit)
  exact ⟨_,by rw [List.length_append,len,n],r.append h,t.append g⟩

#print axioms Entry.access
#print axioms Entry.prefix

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
