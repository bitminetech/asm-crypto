import Proofs.BlsCoreVerifyPoint.ARMPlatform
import Proofs.BlsCoreVerifyPoint.ARMRelease
import Proofs.BlsCoreVerifyPoint.ARMParseRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}


variable {fast : Bool}

structure Fixed (fast : Bool) (a s : State) : Prop where
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors a s
  scalar : fast = false → s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

theorem Fixed.trans (p : Fixed fast a s) (q : Fixed fast s t) : Fixed fast a t :=
  ⟨q.platform.trans p.platform,q.vectors.trans p.vectors,fun h => (q.scalar h).trans (p.scalar h),
    q.fpsr.trans p.fpsr,q.threadPointer.trans p.threadPointer⟩

theorem Fixed.of_full (p : BlsG2Uncompress.ARM64.Platform a s) : Fixed fast a s :=
  ⟨p.regs 18 (by decide),BlsXmd.ARM64.vector_registers p.vectors,fun _ => p.vectors,p.fpsr,p.threadPointer⟩

theorem AtExit.restore (p : Entry l msg dst base a) (h : AtExit l msg base a s)
    (fixed : Fixed fast a s) : Exit fast a s :=
  ⟨spill_valid p.inputs.space,h.1.regs.stack,spill_kept p.inputs.space p.capture h.1.trail,
    p.aligned,h.1.regs.live,fun i => (h.1.effect p).access.reads _ _ (p.read i),
    fixed.platform,fixed.vectors,fixed.scalar,fixed.fpsr,fixed.threadPointer⟩

structure Outcome (l : Layout) (fast : Bool) (a s : State) : Prop where
  abi : BlsXmd.ARM64.ProfileABI fast a s
  pc : s.pc = a.readReg64 .lr
  live : s.status = .Running
  result : Result l (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a)) (memory s)
  effect : Effect l (stack a) (memory a) (memory s)

theorem AtExit.outcome (p : Entry l msg dst base a) (h : AtExit l msg base a s)
    (z : Exit fast a s) : Outcome l fast a (returned s) := by
  have eq : memory (returned s) = memory s := by
    unfold memory
    rw [release_frame,z.unwind.memory]
    rfl
  refine ⟨z.abi,?_,?_,by rw [eq];exact h.2,by rw [eq];exact h.1.effect p⟩
  · rw [release_frame,z.unwind.pc]
  · rw [release_frame,z.unwind.live]

#print axioms Fixed.trans
#print axioms Fixed.of_full
#print axioms AtExit.restore
#print axioms AtExit.outcome

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
