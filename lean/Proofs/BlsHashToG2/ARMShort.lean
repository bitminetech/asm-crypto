import Proofs.BlsHashToG2.ARMRestore
import Proofs.BlsHashToG2.Publish

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsXmd.ARM64 (Same)

open Arm64 (State)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.BlsXmd.ARM64 (vector_registers)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {a s t : Arm64.State} {fast : Bool}

abbrev Output (l : Layout) (a s : Arm64.State) :=
  Answer l a.sp 3296 a.mem s.mem (s.readReg64 .x0)

structure Outcome (l : Layout) (fast : Bool) (a s : State) : Prop where
  answer : Output l a s
  abi : BlsXmd.ARM64.ProfileABI fast a s
  returned : s.pc = a.readReg64 .lr
  live : s.status = .Running

theorem Exit.outcome (h : Exit fast a s) (answer : Output l a s) :
    Outcome l fast a (returned s) := by
  have out := h.unwind
  refine ⟨?_,h.abi,?_,?_⟩
  · unfold Output
    rw [release,out.memory,out.value]
    exact answer
  · rw [release]
    exact out.pc
  · rw [release]
    exact out.live

def shortExit (s : State) := ((afterGate s).writeReg64 .x0 1#64).advancePC

theorem Inputs.short (p : Inputs l msg dst a) (x : CaptureFacts a s) (small : ¬l.fits)
    (align : a.spAligned = true) (live : a.status = .Running)
    (read : ∀ i : Fin 12, a.mem.canRead (a.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Exit fast a (shortExit s) ∧ Output l a (shortExit s) := by
  have f := saved_frame p.room x
  have v := vector_registers x.vectors
  refine ⟨⟨p.room.smaller (by decide : 96 ≤ 3296),x.stack,?_,align,x.live.trans live,
    fun i => f.access.reads _ _ (read i),?_,v,fun _ => x.vectors,x.fpsr,x.threadPointer⟩,?_⟩
  · rw [← x.memory]
    exact fun _ _ => rfl
  · simpa (config := {decide := true}) [shortExit,afterGate,State.readReg64,State.writeReg64,
      State.setPC,State.advancePC,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write] using x.platform
  · exact Answer.insufficient p.room small f

#print axioms Exit.outcome
#print axioms Inputs.short

end Crypto.BlsHashToG2.ARM64.Stages
