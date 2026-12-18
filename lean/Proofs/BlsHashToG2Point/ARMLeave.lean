import Proofs.BlsHashToG2Point.ARMRestore
import Proofs.BlsHashToG2Point.ARMRelease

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

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.BlsXmd.ARM64 (vector_registers)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister frameReturnEvents)

theorem leave_pair (p : Initial base g msg dst a) (q : Initial base g msg dst b) (same : a.readReg64 .lr = b.readReg64 .lr)
    (left : Exit l base c top a s) (right : Exit l base c top b t) :
    ∃ e, List.length e = 7 ∧ Path l base top s e (returned s) ∧
      Path l base top t e (returned t) := by
  have x := Wrapper.release (left.returned_ok p) left.pc left.ready.loaded
  have y := Wrapper.release (right.returned_ok q) right.pc right.ready.loaded
  rw [left.pc,left.stack,same] at x
  rw [right.pc,right.stack] at y
  exact ⟨_,rfl,.wrapper left.ready x,.wrapper right.ready y⟩

#print axioms leave_pair

end Crypto.BlsHashToG2Point.ARM64.Stages
