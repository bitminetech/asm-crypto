import Proofs.BlsHashToG2.ARMMaterials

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



theorem Entry.call_position (p : Entry l msg dst base a) (fits : l.fits) :
    (gateEnd a).pc = base + BitVec.ofNat 64 CallSite.point.start := by
  rw [gateEnd,p.inputs.accept p.capture fits,p.pc]
  rfl

private theorem gate_live (s : State) : (afterGate s).status = s.status := rfl

theorem Entry.running (p : Entry l msg dst base a) : (gateEnd a).status = .Running :=
  (gate_live (start a)).trans (p.capture.live.trans p.live)

theorem Entry.to_worker (p : Entry l msg dst base a) (fits : l.fits) :
    Entered .point base (gateEnd a) (entered .point (gateEnd a)) :=
  entered_effect .point base _ (p.call_position fits)

theorem Entry.launch (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fits : l.fits) (stack : a.sp = b.sp) :
    ∃ e, List.length e ≤ 25 ∧ LinkedExecution (imageAt base) a e (entered .point (gateEnd a)) ∧
      LinkedExecution (imageAt base) b e (entered .point (gateEnd b)) := by
  obtain ⟨e,len,left,right⟩ := p.front_pair q stack
  have ps := p.call_position fits
  have pt := q.call_position fits

  have sp : (gateEnd a).sp = (gateEnd b).sp := by
    change (start a).sp = (start b).sp
    rw [p.capture.stack,q.capture.stack,stack]
  obtain ⟨f,n,s,t⟩ := invoke_paired .point ps pt p.running q.running sp
    (p.image _ p.gated) (q.image _ q.gated)
  exact ⟨e++f,by rw [List.length_append,len];omega,left.append s,right.append t⟩

#print axioms Entry.call_position
#print axioms Entry.running
#print axioms Entry.to_worker
#print axioms Entry.launch

end Crypto.BlsHashToG2.ARM64.Stages
