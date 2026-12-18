import Proofs.BlsHashToG2.RISCVReport
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}

structure View (l : Layout) (a s : CPU) : Prop where
  access : Retained a.mem s.mem
  fixed : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬(stackRegion (a.reg 2) 3392).Contains p →
    s.mem.cells p = a.mem.cells p

theorem View.stack (f : Frame (a.reg 2) 3392 a.mem s.mem) : View l a s :=
  ⟨f.access,fun p _ _ h => f.outside p h⟩

theorem View.refl (a : CPU) : View l a a :=
  ⟨⟨rfl,fun _ _ h => h⟩,fun _ _ _ _ => rfl⟩

def start (a : CPU) := execute capture a
def gateEnd (a : CPU) := afterGate (start a)

structure Entry (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (a : CPU) : Prop where
  inputs : Inputs l msg dst a
  pc : a.pc = base
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 192 + savedOffset 192 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read (a.reg 2 - 304#64 + savedOffset 192 slot) .double).permitted a.mem = true
  msgRead : (Access.read (msg.region.base+16) .double).permitted a.mem = true
  dstRead : (Access.read (dst.region.base+16) .double).permitted a.mem = true
  sizeRead : (Access.read l.scratch.base .double).permitted a.mem = true
  image : ∀ s, View l a s → CodeLoadedAt base s
  code : ∀ s, View l a s → CodeGrants riscvInstructions base s

theorem Entry.header (p : Entry l msg dst base a) (h : Captured a s) : Wrapper.HeaderAccess s := by
  have keep := (saved_frame p.inputs.room h).access
  constructor
  · apply retained_access keep;rw [h.savedMsg,p.inputs.message];exact p.msgRead
  · apply retained_access keep;rw [h.savedDst,p.inputs.domain];exact p.dstRead
  · apply retained_access keep;rw [h.work,p.inputs.work];exact p.sizeRead

theorem Entry.saved (p : Entry l msg dst base a) : View l a (start a) :=
  View.stack (saved_frame p.inputs.room (capture_effect a))

theorem View.gate (h : View l a s) : View l a (afterGate s) :=
  ⟨h.access,h.fixed⟩

theorem Entry.gated (p : Entry l msg dst base a) : View l a (gateEnd a) :=
  p.saved.gate

#print axioms View.stack
#print axioms View.refl
#print axioms Entry.header
#print axioms Entry.saved
#print axioms View.gate
#print axioms Entry.gated

end Crypto.BlsHashToG2.RISCV64.Stages
