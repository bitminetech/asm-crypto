import Proofs.BlsHashToG2Point.ARMRetain
import Proofs.BlsSign.ARMRejected
import Proofs.BlsSign.ARMMulNative
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsSign.ARM64.Multiplier (mul_path mulRoute mul_count mul_public)

structure MulEffect (s t : State) : Prop where
  result : BlsG2Mul.Holds t.mem (BlsG2Mul.ARM64.output s)
    (BlsG2Mul.reference (BlsG2Mul.ARM64.inputScalar s) (BlsG2Mul.ARM64.inputPoint s))
  access : Retained s.mem t.mem
  outside : ∀ p, ¬(pointRegion (BlsG2Mul.ARM64.output s)).Contains p →
    ¬(stackRegion (s.sp) 2720).Contains p → t.mem.cells p = s.mem.cells p
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  output : t.readReg64 .x22 = s.readReg64 .x22
  slot : t.readReg64 .x23 = s.readReg64 .x23
  live : t.status = .Running
  platform : BlsG2Neg.ARM64.samePlatform s t

structure MulRun (c : BlsG2Mul.ARM64.Resources base) (e : List InstructionObservation) (t : State) : Prop where
  path : BlsG2Mul.ARM64.LinkedExecution base c.cpu e t
  route : mulRoute c e
  effect : MulEffect c.cpu t

variable {c d : BlsG2Mul.ARM64.Resources base} {e f : List InstructionObservation}

theorem mul_run (c : BlsG2Mul.ARM64.Resources base) :
    ∃ t e, MulRun c e t := by
  obtain ⟨t,e,path,route,h,value,frame⟩ := mul_path c
  have access := BlsHashToG2Point.ARM64.Stages.linked_retained path
  exact ⟨t,e,path,route,value,access,fun p o k => frame p (not_or.mpr ⟨o,k⟩),
    h.caller.returns,h.caller.stack,h.caller.saved 5,h.caller.saved 6,h.caller.live,h.platform⟩

theorem MulRun.length (h : MulRun c e s) : e.length = BlsG2Mul.ARM64.stepsBound :=
  mul_count h.route

theorem mul_pair (c d : BlsG2Mul.ARM64.Resources base)
    (same : BlsG2Mul.ARM64.Same c.cpu d.cpu) :
    ∃ s t e, e.length = BlsG2Mul.ARM64.stepsBound ∧ MulRun c e s ∧ MulRun d e t := by
  obtain ⟨s,e,h⟩ := mul_run c
  obtain ⟨t,f,k⟩ := mul_run d
  have eq := mul_public h.route k.route same
  subst f
  exact ⟨s,t,e,h.length,h,k⟩

#print axioms mul_run
#print axioms MulRun.length
#print axioms mul_pair

end Crypto.BlsSign.ARM64.Stages
