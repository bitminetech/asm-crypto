import Proofs.BlsHashToG2.ARMAffineEnter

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


open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsXmd.ARM64 (Same)
variable {count off : Nat} {site : CallSite} {u : Arm64.State}

structure Writing (l : Layout) (base : Address) (fast : Bool) (a : Arm64.State) (count off : Nat)
    (s : Arm64.State) : Prop where
  exit : Exit fast a s
  packed : Packing l a.sp 3296 288 count a.mem s.mem
  pc : s.pc = base + BitVec.ofNat 64 off
  output : s.readReg64 .x22 = l.output

theorem packing_view (h : Packing l a.sp 3296 288 count a.mem s.mem) :
    View l a s := ⟨h.access,h.frame⟩

theorem Writing.view (h : Writing l base fast a count off s) : View l a s :=
  packing_view h.packed

open Crypto.ARM64.Imported (ModeledCPUABI)
open Crypto.BlsXmd.ARM64 (vector_registers)

theorem Exit.back (x : Exit fast a s) (p : Entry l msg dst base a)
    (e : Entered site base s (entered site s))
    (live : t.status = .Running) (abi : ModeledCPUABI (entered site s) t)
    (v : View l a t) (same : Same (entered site s).mem t.mem (stackRegion a.sp 96)) :
    Exit fast a t := by
  obtain ⟨r,z,f,tp⟩ := entered_fixed site s
  have vec := abi.vectors.trans z
  rw [e.memory] at same
  exact ⟨x.valid,abi.stack.trans (e.stack.trans x.stack),x.saved.trans same,p.aligned,live,
    fun i => v.access.reads _ _ (p.read i),(congrFun abi.nonvolatile 0).trans (r.trans x.platform),
    (vector_registers vec).trans x.vectors,fun b => vec.trans (x.scalar b),
    abi.fpsr.trans (f.trans x.fpsr),abi.threadPointer.trans (tp.trans x.threadPointer)⟩

#print axioms packing_view
#print axioms Writing.view
#print axioms Exit.back

end Crypto.BlsHashToG2.ARM64.Stages
