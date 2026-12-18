import Proofs.BlsHashToG2.X86Entry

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

def frontEvents (base : Val) (a : Cpu) :=
  Wrapper.captureEvents base (a.regs.get .rsp) ++ record (start a).rip gate (Wrapper.headerRows (start a))

theorem Entry.front (p : Entry l msg dst base fast ra a) :
    LinkedReplay (profileWrapperFamily fast base) ra a (frontEvents base a) (gateEnd a) := by
  have entered := Wrapper.capture_linked p.pc p.live (p.image _ (.refl _)) p.code
    (Wrapper.capture_grants _ _ p.live p.save)
  have pos : (start a).rip = base+29#64 := by rw [p.capture.pc,p.pc]
  have target : canonical ((start a).rip + 280#64) = true := by
    rw [pos,BitVec.add_assoc];exact p.reject
  have checked := Wrapper.header_linked pos p.capture.live (p.image _ p.saved) p.code
    (p.header p.capture) target
  exact entered.append checked

theorem Entry.front_pair (p : Entry l msg dst base fast ra a) (q : Entry l msg dst base fast rb b)
    (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 16 ∧ LinkedReplay (profileWrapperFamily fast base) ra a e (gateEnd a) ∧
      LinkedReplay (profileWrapperFamily fast base) rb b e (gateEnd b) := by
  have eq : frontEvents base a = frontEvents base b := by
    rw [frontEvents,frontEvents,Wrapper.headerRows,Wrapper.headerRows,stack,
      p.capture.pc,q.capture.pc,p.pc,q.pc,
      p.capture.savedMsg,q.capture.savedMsg,p.inputs.message,q.inputs.message,
      p.capture.savedDst,q.capture.savedDst,p.inputs.domain,q.inputs.domain,
      p.capture.work,q.capture.work,p.inputs.work,q.inputs.work]
  exact ⟨_,rfl,p.front,eq.symm ▸ q.front⟩

#print axioms Entry.front
#print axioms Entry.front_pair

end Crypto.BlsHashToG2.X86_64.Stages
