import Proofs.BlsHashToG2Point.ARMFront

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {top : BitVec 64} {c : Context}

structure HashStart (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a s : Arm64.State) : Prop where
  prepared : PreparedHash base g msg dst s
  frame : Footprint l (a.sp) 3008 a.mem s.mem .field0
  saved : Footprint l top 2912 (l.initialized (captured a).mem) s.mem .field0
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}


structure Calling (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) (a s : Arm64.State) : Prop where
  pc : s.pc = base + 76#64
  stack : s.sp = top
  frame : Footprint l (a.sp) 3008 a.mem s.mem .field0
  ready : ReadyToBranch base s
  facts : HeaderFacts l msg dst (captured a) s

theorem Initial.calling (p : Initial base g msg dst a) :
    Calling base g msg dst a (headerState (captured a)) := by
  have facts := saved_inputs p.inputs p.capture
  have frame := through_header p.inputs p.capture facts
  have pc := p.here p.capture
  have start := p.atTop p.capture
  refine ⟨?_,facts.stack.trans start,frame,p.ready frame (facts.live.trans (p.capture.live.trans p.live)),facts⟩
  · rw [facts.pc,pc,BitVec.add_assoc];rfl

private theorem header_fixed (s : Arm64.State) :
    ((headerState s).readReg64 .x18 = s.readReg64 .x18) ∧ ((headerState s).vregs = s.vregs) ∧ ((headerState s).fpsr = s.fpsr) ∧ ((headerState s).tpidrEl0 = s.tpidrEl0) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Initial.start (p : Initial base g msg dst a) (h : Calling base g msg dst a s)
    (he : s = headerState (captured a)) :
    HashStart base g msg dst a (entered .xmd s) := by
  have r := entered_effect .xmd base s h.pc
  have full : Footprint l (a.sp) 3008 a.mem (entered .xmd s).mem .field0 := by
    rw [r.memory];exact h.frame
  have image := p.hash _ full (r.pc.trans p.hashBase.symm) (r.stack.trans h.stack) r.link
  refine ⟨prepare_hash h.facts h.pc h.stack p.hashBase h.ready.live image,full,?_,?_ ,?_ ,?_ ,?_ ⟩
  · rw [r.memory,h.facts.memory];exact .start _

  all_goals obtain ⟨u,v,w,y⟩ := entered_fixed .xmd s
  all_goals obtain ⟨f0,f1,f2,f3⟩ := header_fixed (captured a)
  · apply u.trans
    rw [he]
    exact f0.trans p.capture.platform
  · apply v.trans
    rw [he]
    exact f1.trans p.capture.vectors
  · apply w.trans
    rw [he]
    exact f2.trans p.capture.fpsr
  · apply y.trans
    rw [he]
    exact f3.trans p.capture.threadPointer

#print axioms Initial.calling
#print axioms Initial.start

end Crypto.BlsHashToG2Point.ARM64.Stages
