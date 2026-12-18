import Proofs.BlsHashToG2Point.ARMOutcome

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
open Crypto.BlsXmd.ARM64 (ProfileABI)

inductive Serial (base : BitVec 64) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) :
    Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | finish {a s t e f} (body : Body base g msg dst a e s)
      (release : Path l base top s f t) : Serial base g msg dst a (e ++ f) t

theorem serial_pair (p : Initial base g msg dst a) (q : Initial base g msg dst b) (same : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ u v e, List.length e ≤ 23 + g.plan.workerCost + suffixBound + 7 ∧
      Serial base g msg dst a e u ∧ Serial base g msg dst b e v ∧
      Outcome l c a u ∧ Outcome l c b v := by
  obtain ⟨s,t,e,n,x,y⟩ := body_pair p q
  have left := x.exit p
  have right := y.exit q
  obtain ⟨f,k,i,j⟩ := leave_pair p q same left right
  refine ⟨_,_,e ++ f,?_,.finish x i,.finish y j,left.outcome p,right.outcome q⟩
  rw [List.length_append,k]
  exact Nat.add_le_add_right n _

#print axioms serial_pair

end Crypto.BlsHashToG2Point.ARM64.Stages
