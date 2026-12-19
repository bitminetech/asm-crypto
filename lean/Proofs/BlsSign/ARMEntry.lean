import Proofs.BlsSign.Decoded
import Proofs.BlsSign.ARMArrival
import Proofs.BlsSign.ARMBranches
import Proofs.BlsSign.ARMReport
import Proofs.BlsHashToG2Point.ARMInitial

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

structure View (l : Layout) (a s : Arm64.State) : Prop where
  access : Retained a.mem s.mem
  fixed : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬(stackRegion a.sp 3136).Contains p →
    s.mem.cells p = a.mem.cells p

theorem View.stack (f : Frame a.sp 3136 a.mem s.mem) : View l a s :=
  ⟨f.access,fun p _ _ h => f.outside p h⟩

theorem View.refl (a : Arm64.State) : View l a a :=
  ⟨⟨rfl,fun _ _ h => h⟩,fun _ _ _ _ => rfl⟩

def start (a : Arm64.State) := captured a

structure Entry (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (a : Arm64.State) : Prop where
  inputs : Inputs l msg dst a
  pc : a.pc = base
  live : a.status = .Running
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  msgRead : a.mem.canRead (msg.region.base+16#64) 8 = true
  literal : dst.region.base = base + 34200#64
  sizeRead : a.mem.canRead l.scratch.base 8 = true
  image : ∀ s, View l a s → (imageAt base .wrapper).CodeLoaded s.mem

theorem Entry.capture (p : Entry l msg dst base a) : CaptureFacts a (start a) :=
  capture_effect a p.aligned p.frame p.save

theorem Entry.saved (p : Entry l msg dst base a) : View l a (start a) :=
  View.stack (saved_frame p.inputs.room (p.capture))

theorem View.gate (h : View l a s) : View l a (afterGate s) :=
  ⟨h.access,h.fixed⟩

open Crypto.HMACSHA256.ARM64 (frameMem)

def inputKey (l : Layout) (a : State) := Crypto.Kzg.FrFromDigest.digestAt a.mem l.key

structure ParsedFrame (l : Layout) (msg : Input l.child l.msg) (a s : State) : Prop where
  data : Decoded l (a.sp) 3136 96 32 a.mem (frameMem a 96#64) s.mem
  stack : s.sp = a.sp - 128#64
  message : s.readReg64 .x20 = msg.region.base
  work : s.readReg64 .x21 = l.scratch.base
  signature : s.readReg64 .x22 = l.output
  live : s.status = .Running
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

theorem ParsedFrame.view (h : ParsedFrame l msg a s) : View l a s := View.stack h.data.frame

theorem ParsedFrame.header (p : Entry l msg dst base a) (h : ParsedFrame l msg a s) :
    Wrapper.HeaderAccess s := by
  have keep := h.data.frame.access
  constructor
  · rw [h.message];exact keep.reads _ _ p.msgRead
  · rw [h.work];exact keep.reads _ _ p.sizeRead

#print axioms View.stack
#print axioms View.refl
#print axioms Entry.capture
#print axioms Entry.saved
#print axioms View.gate
#print axioms ParsedFrame.view
#print axioms ParsedFrame.header

end Crypto.BlsSign.ARM64.Stages
