import Proofs.BlsCoreVerifyPoint.ARMExactDriver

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

theorem body_exact (p : Initial base g msg dst a) (q : Initial base g msg dst b) :
    ∃ u v e, List.length e ≤ 23 + g.plan.workerCost + suffixBound ∧
      Body base g msg dst a e u ∧ Body base g msg dst b e v ∧
      ExactState l u ∧ ExactState l v := by
  obtain ⟨s,t,e,n,x,y,i,j⟩ := prefix_pair p q
  obtain ⟨u,v,f,k,r,z⟩ := g.expand p.msgGrant p.dstGrant i.prepared.setup j.prepared.setup
    i.prepared.code j.prepared.code (i.prepared.link.trans j.prepared.link.symm)
  obtain ⟨a',b',log,m,fst,snd,left,right,hx,hy⟩ := suffix_exact
    (p.continueWith i r) (q.continueWith j z) (i.resume r) (j.resume z)
  refine ⟨a',b',(e ++ f) ++ log,?_,.run x i r fst left,.run y j z snd right,hx,hy⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n k) m

theorem serial_exact (p : Initial base g msg dst a) (q : Initial base g msg dst b) (same : a.readReg64 .lr = b.readReg64 .lr) :
    ∃ u v e, List.length e ≤ 23 + g.plan.workerCost + suffixBound + 7 ∧
      Serial base g msg dst a e u ∧ Serial base g msg dst b e v ∧
      Outcome l c a u ∧ Outcome l c b v ∧
      ExactState l u ∧ ExactState l v := by
  obtain ⟨s,t,e,n,x,y,hx,hy⟩ := body_exact p q
  have left := x.exit p
  have right := y.exit q
  obtain ⟨f,k,i,j⟩ := leave_pair p q same left right
  refine ⟨_,_,e ++ f,?_,.finish x i,.finish y j,left.outcome p,right.outcome q,?_,?_⟩
  · rw [List.length_append,k]
    exact Nat.add_le_add_right n _
  · have o := left.returned_ok p
    unfold ExactState
    rw [o.memory,o.value]
    exact hx
  · have o := right.returned_ok q
    unfold ExactState
    rw [o.memory,o.value]
    exact hy

#print axioms body_exact
#print axioms serial_exact

end Crypto.BlsHashToG2Point.ARM64.Stages
