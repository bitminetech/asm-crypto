import Proofs.BlsHashToG2.X86Front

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


def shortRun (a : Cpu) := execute finish (report .short (gateEnd a))

theorem Entry.short_case (p : Entry l msg dst base fast ra a) (small : ¬ l.fits) :
    let s := report .short (gateEnd a)
    Exit a s ∧ Outcome l a (shortRun a) := by
  obtain ⟨x,y⟩ := p.inputs.short p.capture small p.link
  exact ⟨x,x.outcome y⟩

theorem Entry.short_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (small : ¬l.fits) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 25 ∧ LinkedReplay (profileWrapperFamily fast base) ra a e (shortRun a) ∧
      LinkedReplay (profileWrapperFamily fast base) rb b e (shortRun b) ∧
      Outcome l a (shortRun a) ∧ Outcome l b (shortRun b) := by
  obtain ⟨e,len,left,right⟩ := p.front_pair q stack
  obtain ⟨x,y⟩ := p.short_case small
  obtain ⟨u,v⟩ := q.short_case small
  have pc : (gateEnd a).rip = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
    rw [gateEnd,p.inputs.reject p.capture small,p.pc];rfl
  have qc : (gateEnd b).rip = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
    rw [gateEnd,q.inputs.reject q.capture small,q.pc];rfl
  have sp (s : Cpu) : (afterGate s).regs.get .rsp = s.regs.get .rsp := by
    simp (config := {decide := true}) [afterGate,Regs.get_set_ne]
  have same : (gateEnd a).regs.get .rsp = (gateEnd b).regs.get .rsp := by
    rw [gateEnd,gateEnd,sp,sp,p.capture.stack,q.capture.stack,stack]
  obtain ⟨f,n,s,t⟩ := report_return .short pc qc same (p.image _ p.gated) (q.image _ q.gated)
    p.code q.code x u (p.grants x) (q.grants u)
  exact ⟨e++f,by rw [List.length_append,len,n],left.append s,right.append t,y,v⟩

#print axioms Entry.short_case
#print axioms Entry.short_pair

end Crypto.BlsHashToG2.X86_64.Stages
