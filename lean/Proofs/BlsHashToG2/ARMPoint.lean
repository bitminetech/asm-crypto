import Proofs.BlsHashToG2.ARMLaunch
import Proofs.BlsHashToG2Point.ARMSerial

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


open Crypto.BlsXmd.ARM64 (Context)
open BlsHashToG2Point.ARM64 (Grant)
open BlsHashToG2Point.ARM64.Stages (Serial Initial suffixBound serial_pair)

variable {top : Address} {c : Context} {g : Grant l.child c top}

def workerBase (base : Address) := base + BitVec.ofInt 64 CallSite.point.delta
def request (a : Arm64.State) := entered .point (gateEnd a)

structure Setup (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (g : Grant l.child c top) (a : Arm64.State) : Prop where
  materials : Materials l (workerBase base) g msg dst a

theorem Setup.initial (p : Entry l msg dst base a) (h : Setup l msg dst base g a) (fits : l.fits) :
    Initial (workerBase base) g msg dst (request a) := by
  have r := p.to_worker fits
  have w := p.inputs.worker p.capture fits r
  exact w.initial fits p h.materials r.pc (r.live.trans p.running)

noncomputable def throughCost (g : Grant l.child c top) := 25 + (23 + g.plan.workerCost + suffixBound + 7)

inductive Through (base : Address) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child l.dst) :
    Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | run {a u e f} (front : LinkedExecution (imageAt base) a e (request a))
      (point : Serial (workerBase base) g msg dst (request a) f u) :
      Through base g msg dst a (e ++ f) u

theorem through_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fits : l.fits) (stack : a.sp = b.sp)
    (x : Setup l msg dst base g a) (y : Setup l msg dst base g b) :
    ∃ u v e, List.length e ≤ throughCost g ∧ Through base g msg dst a e u ∧
      Through base g msg dst b e v ∧
      BlsHashToG2Point.ARM64.Stages.Outcome l.child c (request a) u ∧
      BlsHashToG2Point.ARM64.Stages.Outcome l.child c (request b) v := by
  obtain ⟨e,len,left,right⟩ := p.launch q fits stack

  have same : (request a).readReg64 .lr = (request b).readReg64 .lr :=
    (p.to_worker fits).link.trans (q.to_worker fits).link.symm
  obtain ⟨u,v,f,n,i,j,r,s⟩ := serial_pair (x.initial p fits) (y.initial q fits) same
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len n,
    .run left i,.run right j,r,s⟩

#print axioms Setup.initial
#print axioms through_pair

end Crypto.BlsHashToG2.ARM64.Stages
