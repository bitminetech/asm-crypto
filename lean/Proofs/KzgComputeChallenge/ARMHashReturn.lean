import Proofs.KzgComputeChallenge.ARMHashKeep

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.ARM64.SHA (PreservedVectors)

def finalOrigin (s u : State) := {s with vregs := u.vregs}

structure VectorFrame (image : HashImage) (s v : State) : Prop where
  kept : PreservedVectors s v
  scalar : image.fast = false → v.vregs = s.vregs

def Digest (s v : State) (size : Nat) :=
  toLE 32 (readLimbs v.mem (buffers s size).digest.base).value =
    Crypto.Kzg.Challenge.referenceBytes (inputBlob s) (commitment s)

theorem resume_hash {image : HashImage} {load : HashLoad image c}
    {env : Environment rom base s size} {fpcr : BitVec 32} {events : Trace} (a : Hashing c u)
    (run : HashRun load a env fpcr tick events v) :
    Digest s v size ∧ Resume s (finalOrigin s v) v ∧ v.pc = base + 140#64 ∧
    v.readReg64 .x22 = (buffers s size).output.base ∧ v.readReg64 .x24 = (buffers s size).point.base ∧
    VectorFrame image s v := by
  have result := run.result
  have abi := result.abi
  refine ⟨?_,⟨abi.stack.trans a.args.stack,result.live,abi.threadPointer.trans a.anchor.thread,rfl,
    abi.fpsr.trans a.anchor.fpsr,(congrFun abi.nonvolatile 0).trans a.anchor.x18⟩,
    result.returned.trans a.link,(congrFun abi.nonvolatile 4).trans a.dest,
    (congrFun abi.nonvolatile 6).trans a.point,?_,fun h => (abi.scalar h).trans a.anchor.vectors⟩
  · unfold Digest
    rw [← a.args.result_area]
    exact result.value
  · intro r lo hi
    have eq := abi.vectors r lo hi
    change v.readVReg128 r = u.readVReg128 r at eq
    simpa only [Arm64.State.readVReg128,a.anchor.vectors] using eq

#print axioms resume_hash
end Crypto.Kzg.ComputeChallenge.ARM64
