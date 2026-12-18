import Proofs.BlsHashToG2.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


def frontEvents (base : Address) (a : State) :=
  Wrapper.captureEvents base a.sp ++ Wrapper.headerEvents (start a)

theorem Entry.front (p : Entry l msg dst base a) :
    LinkedExecution (imageAt base) a (frontEvents base a) (gateEnd a) := by
  have entered := Wrapper.capture_linked a p.pc p.live (p.image _ (.refl _)) p.aligned p.frame p.save
  have pos : (start a).pc = base+48#64 := by rw [p.capture.pc,p.pc]
  have checked := Wrapper.header_linked (start a) pos (p.capture.live.trans p.live)
    (p.image _ p.saved) (p.header p.capture)
  exact entered.append checked

theorem Entry.front_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (stack : a.sp = b.sp) :
    ∃ e, List.length e = 19 ∧ LinkedExecution (imageAt base) a e (gateEnd a) ∧
      LinkedExecution (imageAt base) b e (gateEnd b) := by
  have pos : (afterGate (start a)).pc = (afterGate (start b)).pc := by
    by_cases fits : l.fits
    · rw [p.inputs.accept p.capture fits,q.inputs.accept q.capture fits,p.pc,q.pc]
    · rw [p.inputs.reject p.capture fits,q.inputs.reject q.capture fits,p.pc,q.pc]
  have eq : frontEvents base a = frontEvents base b := by
    rw [frontEvents,frontEvents,Wrapper.headerEvents,Wrapper.headerEvents,pos,
      p.capture.pc,q.capture.pc,p.pc,q.pc,p.capture.stack,q.capture.stack,stack,
      p.capture.savedMsg,q.capture.savedMsg,p.inputs.message,q.inputs.message,
      p.capture.savedDst,q.capture.savedDst,p.inputs.domain,q.inputs.domain,
      p.capture.work,q.capture.work,p.inputs.work,q.inputs.work]
  exact ⟨_,rfl,p.front,eq.symm ▸ q.front⟩

#print axioms Entry.front
#print axioms Entry.front_pair

end Crypto.BlsHashToG2.ARM64.Stages
