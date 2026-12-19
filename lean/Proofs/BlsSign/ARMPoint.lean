import Proofs.BlsSign.ARMRequest
import Proofs.BlsHashToG2Point.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.BlsSkToPk (accepted)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsXmd.ARM64 (Context)
open BlsHashToG2Point.ARM64 (Grant)
open BlsHashToG2Point.ARM64.Stages (Serial Initial suffixBound serial_pair)

variable {top : Address} {c : Context} {g : Grant l.child c top}

def workerBase (base : Address) := base + BitVec.ofInt 64 CallSite.point.delta
def request (a : Arm64.State) := entered .point (afterGate a)

structure Setup (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (g : Grant l.child c top) (a : Arm64.State) : Prop where
  materials : Materials l (workerBase base) g msg dst a

theorem Setup.initial (p : Entry l msg dst base a) (h : Setup l msg dst base g a) (d : Decided l msg base a s) (ok : accepted (inputKey l a) = true)
    (fits : l.fits) :
    Initial (workerBase base) g msg dst (request s) := by
  have r := d.to_worker p ok fits
  have w := (d.worker p ok fits r).1
  exact w.initial fits p h.materials r.pc (r.live.trans d.frame.gate.live)

noncomputable def throughCost (g : Grant l.child c top) := 13 + (23 + g.plan.workerCost + suffixBound + 7)

inductive Through (base : Address) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) :
    Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | run {a u e f} (front : LinkedExecution (imageAt base) a e (request a))
      (point : Serial (workerBase base) g msg dst (request a) f u) :
      Through base g msg dst a (e ++ f) u

theorem through_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (d : Decided l msg base a s) (f : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (stack : a.sp = b.sp)
    (x : Setup l msg dst base g a) (y : Setup l msg dst base g b) :
    ∃ u v e, List.length e ≤ throughCost g ∧ Through base g msg dst s e u ∧
      Through base g msg dst t e v ∧
      BlsHashToG2Point.ARM64.Stages.Outcome l.child c (request s) u ∧
      BlsHashToG2Point.ARM64.Stages.Outcome l.child c (request t) v := by
  obtain ⟨e,len,left,right⟩ := d.request_pair p q f ok ok' fits stack

  have same : (request s).readReg64 .lr = (request t).readReg64 .lr :=
    (d.to_worker p ok fits).link.trans (f.to_worker q ok' fits).link.symm
  obtain ⟨u,v,events,n,i,j,r,res⟩ := serial_pair (x.initial p d ok fits) (y.initial q f ok' fits) same
  exact ⟨u,v,e++events,by rw [List.length_append];exact Nat.add_le_add len n,
    .run left i,.run right j,r,res⟩

#print axioms Setup.initial
#print axioms through_pair

end Crypto.BlsSign.ARM64.Stages
