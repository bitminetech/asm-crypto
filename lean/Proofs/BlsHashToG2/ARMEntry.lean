import Proofs.BlsHashToG2.ARMReport
import Proofs.BlsHashToG2Point.ARMInitial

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

structure View (l : Layout) (a s : Arm64.State) : Prop where
  access : Retained a.mem s.mem
  fixed : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬(stackRegion a.sp 3296).Contains p →
    s.mem.cells p = a.mem.cells p

theorem View.stack (f : Frame a.sp 3296 a.mem s.mem) : View l a s :=
  ⟨f.access,fun p _ _ h => f.outside p h⟩

theorem View.refl (a : Arm64.State) : View l a a :=
  ⟨⟨rfl,fun _ _ h => h⟩,fun _ _ _ _ => rfl⟩

def start (a : Arm64.State) := captured a
def gateEnd (a : Arm64.State) := afterGate (start a)

structure Entry (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (a : Arm64.State) : Prop where
  inputs : Inputs l msg dst a
  pc : a.pc = base
  live : a.status = .Running
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  msgRead : a.mem.canRead (msg.region.base+16#64) 8 = true
  dstRead : a.mem.canRead (dst.region.base+16#64) 8 = true
  sizeRead : a.mem.canRead l.scratch.base 8 = true
  image : ∀ s, View l a s → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l msg dst base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.header (p : Entry l msg dst base a) (h : CaptureFacts a s) : Wrapper.HeaderAccess s := by
  have keep := (saved_frame p.inputs.room h).access
  constructor
  · rw [h.savedMsg,p.inputs.message];exact keep.reads _ _ p.msgRead
  · rw [h.savedDst,p.inputs.domain];exact keep.reads _ _ p.dstRead
  · rw [h.work,p.inputs.work];exact keep.reads _ _ p.sizeRead

theorem Entry.saved (p : Entry l msg dst base a) : View l a (start a) :=
  View.stack (saved_frame p.inputs.room (p.capture))

theorem View.gate (h : View l a s) : View l a (afterGate s) :=
  ⟨h.access,h.fixed⟩

theorem Entry.gated (p : Entry l msg dst base a) : View l a (gateEnd a) :=
  p.saved.gate

#print axioms View.stack
#print axioms View.refl
#print axioms Entry.capture
#print axioms Entry.header
#print axioms Entry.saved
#print axioms View.gate
#print axioms Entry.gated

end Crypto.BlsHashToG2.ARM64.Stages
