import Proofs.BlsSign.ARMRestore
import Proofs.BlsSign.Result
import Proofs.BlsSkToPk.Input

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsXmd.ARM64 (Same)

open Arm64 (State)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.BlsXmd.ARM64 (vector_registers)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {a s t : Arm64.State} {fast : Bool}

abbrev Output (l : Layout) (a s : Arm64.State) :=
  Answer l (Crypto.Kzg.FrFromDigest.digestAt a.mem l.key) a.sp 3136 a.mem s.mem (s.readReg64 .x0)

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

#print axioms Exit.outcome

end Crypto.BlsSign.ARM64.Stages
