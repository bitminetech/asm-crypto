import Proofs.BlsSign.Decoded
import Proofs.BlsSign.RISCVArrival
import Proofs.BlsSign.RISCVBranches
import Proofs.BlsSign.RISCVReport
import Proofs.BlsHashToG2Point.RISCVInitial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}

structure View (l : Layout) (a s : CPU) : Prop where
  access : Retained a.mem s.mem
  fixed : ∀ p, ¬l.work.Contains p → ¬l.out.Contains p → ¬(stackRegion (a.reg 2) 3232).Contains p →
    s.mem.cells p = a.mem.cells p

theorem View.stack (f : Frame (a.reg 2) 3232 a.mem s.mem) : View l a s :=
  ⟨f.access,fun p _ _ h => f.outside p h⟩

theorem View.refl (a : CPU) : View l a a :=
  ⟨⟨rfl,fun _ _ h => h⟩,fun _ _ _ _ => rfl⟩

def start (a : CPU) := execute capture a

structure Entry (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (a : CPU) : Prop where
  inputs : Inputs l msg dst a
  pc : a.pc = base
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 32 + savedOffset 32 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read (a.reg 2 - 144#64 + savedOffset 32 slot) .double).permitted a.mem = true
  msgRead : (Access.read (msg.region.base+16) .double).permitted a.mem = true
  literal : dst.region.base = base + 27672#64
  sizeRead : (Access.read l.scratch.base .double).permitted a.mem = true
  image : ∀ s, View l a s → CodeLoadedAt base s
  code : ∀ s, View l a s → CodeGrants riscvInstructions base s

theorem Entry.saved (p : Entry l msg dst base a) : View l a (start a) :=
  View.stack (saved_frame p.inputs.room (capture_effect a))

theorem View.gate (h : View l a s) : View l a (afterGate s) :=
  ⟨h.access,h.fixed⟩


def inputKey (l : Layout) (a : CPU) := Crypto.Kzg.FrFromDigest.digestAt a.mem l.key

structure ParsedFrame (l : Layout) (msg : Input l.child l.msg) (a s : CPU) : Prop where
  data : Decoded l (a.reg 2) 3232 112 32 a.mem (spills a) s.mem
  stack : s.reg 2 = a.reg 2 - 144#64
  message : s.reg 18 = msg.region.base
  work : s.reg 19 = l.scratch.base
  signature : s.reg 20 = l.output
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4

theorem ParsedFrame.view (h : ParsedFrame l msg a s) : View l a s := View.stack h.data.frame

theorem ParsedFrame.header (p : Entry l msg dst base a) (h : ParsedFrame l msg a s) :
    Wrapper.HeaderAccess s := by
  have keep := h.data.frame.access
  constructor
  · apply retained_access keep;rw [h.message];exact p.msgRead
  · apply retained_access keep;rw [h.work];exact p.sizeRead

#print axioms View.stack
#print axioms View.refl
#print axioms Entry.saved
#print axioms View.gate
#print axioms ParsedFrame.view
#print axioms ParsedFrame.header

end Crypto.BlsSign.RISCV64.Stages
