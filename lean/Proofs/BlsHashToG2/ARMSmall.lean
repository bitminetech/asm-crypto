import Proofs.BlsHashToG2.ARMFront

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



def shortRun (a : State) := returned (report .short (gateEnd a))

theorem Entry.short_case (p : Entry l msg dst base a) (small : ¬ l.fits) :
    let s := report .short (gateEnd a)
    Exit fast a s ∧ Outcome l fast a (shortRun a) := by
  obtain ⟨x,y⟩ := p.inputs.short (fast := fast) p.capture small p.aligned p.live p.read
  exact ⟨x,x.outcome y⟩

theorem Entry.short_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (small : ¬l.fits) (stack : a.sp = b.sp) (link : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ e, List.length e = 28 ∧ LinkedExecution (imageAt base) a e (shortRun a) ∧
      LinkedExecution (imageAt base) b e (shortRun b) ∧
      Outcome l fast a (shortRun a) ∧ Outcome l fast b (shortRun b) := by
  obtain ⟨e,len,left,right⟩ := p.front_pair q stack
  obtain ⟨x,y⟩ := p.short_case (fast := fast) small
  obtain ⟨u,v⟩ := q.short_case (fast := fast) small
  have pc : (gateEnd a).pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
    rw [gateEnd,p.inputs.reject p.capture small,p.pc];rfl
  have qc : (gateEnd b).pc = base + BitVec.ofNat 64 (Wrapper.reportOffset .short) := by
    rw [gateEnd,q.inputs.reject q.capture small,q.pc];rfl
  have s := report_return .short pc (p.image _ p.gated) x
  have t := report_return .short qc (q.image _ q.gated) u
  have sp : (gateEnd a).sp = (gateEnd b).sp := by
    change (start a).sp = (start b).sp
    rw [p.capture.stack,q.capture.stack,stack]
  rw [sp,link] at s
  refine ⟨_,?_,left.append s,right.append t,y,v⟩
  rw [List.length_append,len]
  rfl

#print axioms Entry.short_case
#print axioms Entry.short_pair

end Crypto.BlsHashToG2.ARM64.Stages
