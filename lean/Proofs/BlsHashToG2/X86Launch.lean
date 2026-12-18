import Proofs.BlsHashToG2.X86Materials

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}


theorem Entry.call_position (p : Entry l msg dst base fast ra a) (fits : l.fits) :
    (gateEnd a).rip = base + BitVec.ofNat 64 CallSite.point.start := by
  rw [gateEnd,p.inputs.accept p.capture fits,p.pc]
  rfl

theorem Entry.running (p : Entry l msg dst base fast ra a) : (gateEnd a).ms = none :=
  p.capture.live

theorem Entry.to_worker (p : Entry l msg dst base fast ra a) (fits : l.fits)
    (target : canonical (CallSite.point.target fast base) = true) :
    Entered fast base .point (gateEnd a) (entered fast .point (gateEnd a)) :=
  entered_effect .point (p.call_position fits) p.running target

def Push (auth : Authority) (a : Cpu) :=
  ∀ p, DataByte ⟨true,a.regs.get .rsp - 248#64 - 8#64,8⟩ p →
    canonical p = true ∧ auth.writable p

theorem Entry.gate_sp (p : Entry l msg dst base fast ra a) :
    (gateEnd a).regs.get .rsp = a.regs.get .rsp - 248#64 :=
  (gate_fixed (start a)).2.2.2.2.trans p.capture.stack

theorem Entry.push (p : Entry l msg dst base fast ra a) (h : Push ra a) :
    LinkAccess ra (gateEnd a) := by
  unfold LinkAccess
  rw [p.gate_sp]
  exact h

theorem Entry.launch (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (fits : l.fits) (stack : (a.regs.get .rsp) = (b.regs.get .rsp)) (pa : Push ra a) (pb : Push rb b) :
    ∃ e, List.length e ≤ 22 ∧ LinkedReplay (profileWrapperFamily fast base) ra a e (entered fast .point (gateEnd a)) ∧
      LinkedReplay (profileWrapperFamily fast base) rb b e (entered fast .point (gateEnd b)) := by
  obtain ⟨e,len,left,right⟩ := p.front_pair q stack
  have ps := p.call_position fits
  have pt := q.call_position fits

  have sp : (gateEnd a).regs.get .rsp = (gateEnd b).regs.get .rsp := by
    rw [p.gate_sp,q.gate_sp,stack]
  obtain ⟨f,s,t,n⟩ := invoke_paired .point ps pt p.running q.running sp
    (p.image _ p.gated) (q.image _ q.gated) p.code q.code
    ((p.push pa).invoke .point ps p.running p.code) ((q.push pb).invoke .point pt q.running q.code)
  exact ⟨e++f,by rw [List.length_append,len];omega,left.append s,right.append t⟩

#print axioms Entry.call_position
#print axioms Entry.running
#print axioms Entry.to_worker
#print axioms Entry.gate_sp
#print axioms Entry.push
#print axioms Entry.launch

end Crypto.BlsHashToG2.X86_64.Stages
