import Proofs.BlsSign.X86NativeParser
import Proofs.BlsSign.X86Short
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
variable {auth : Authority}
variable {ra rb : Authority}
open Crypto.BlsSkToPk.X86_64 (secretOut)

def Push (auth : Authority) (a : Cpu) :=
  ∀ p, DataByte ⟨true,a.regs.get .rsp - 88#64 - 8#64,8⟩ p →
    canonical p = true ∧ auth.writable p

theorem Push.at_stack (h : Push auth a) (sp : s.regs.get .rsp = a.regs.get .rsp - 88#64) :
    LinkAccess auth s := by
  unfold LinkAccess
  rw [sp]
  exact h

structure Front (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  entry : Entry l msg dst base fast auth a
  push : Push auth a
  target : canonical (CallSite.secret.target fast base) = true
  installed : Installed fast base auth (launch fast a)

theorem Front.launched (x : Front l msg dst base fast auth a) : Launched l msg fast base a (launch fast a) :=
  x.entry.at_parser x.target

theorem Front.begin_pair (x : Front l msg dst base fast ra a) (y : Front l msg dst base fast rb b)
    (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e ≤ 25 ∧ LinkedReplay (profileWrapperFamily fast base) ra a e (launch fast a) ∧
      LinkedReplay (profileWrapperFamily fast base) rb b e (launch fast b) := by
  have p := x.entry
  have q := y.entry
  have left := Wrapper.capture_linked p.pc p.live (p.image _ (.refl _)) p.code
    (Wrapper.capture_grants _ _ p.live p.save)
  have right := Wrapper.capture_linked q.pc q.live (q.image _ (.refl _)) q.code
    (Wrapper.capture_grants _ _ q.live q.save)
  have u := p.capture
  have v := q.capture
  rw [stack] at left
  have len : (Wrapper.captureEvents base (b.regs.get .rsp)).length = 11 := rfl
  have ps : (start a).rip = base+26#64 := by rw [u.pc,p.pc]
  have pt : (start b).rip = base+26#64 := by rw [v.pc,q.pc]
  have same : (start a).regs.get .rsp = (start b).regs.get .rsp := by rw [u.stack,v.stack,stack]
  obtain ⟨f,i,j,n⟩ := invoke_paired .secret ps pt u.live v.live same
    (p.image _ p.saved) (q.image _ q.saved) p.code q.code
    ((x.push.at_stack u.stack).invoke _ ps u.live p.code)
    ((y.push.at_stack v.stack).invoke _ pt v.live q.code)
  exact ⟨_,by rw [List.length_append,len];omega,left.append i,right.append j⟩

#print axioms Push.at_stack
#print axioms Front.launched
#print axioms Front.begin_pair

end Crypto.BlsSign.X86_64.Stages
