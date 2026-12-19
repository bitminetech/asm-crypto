import Proofs.BlsCoreVerifyPoint.X86ExactDriver

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.X86_64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (DataByte)
open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.X86_64.SHA (stablePlatform)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Cpu} {e f : List Event}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.X86_64 (frame_saved_word frame_saved_memory savedOffset savedBase pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)

theorem body_exact (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) :
    ∃ u v e, List.length e ≤ 21 + g.plan.workerCost + suffixBound ∧
      Body base auth g msg dst a e u ∧ Body base auth g msg dst b e v ∧
      ExactState l u ∧ ExactState l v := by
  obtain ⟨s,t,e,n,x,y,i,j⟩ := prefix_pair p q
  obtain ⟨u,v,f,k,r,z⟩ := g.expand p.msgGrant p.dstGrant i.prepared.setup j.prepared.setup
    i.prepared.code j.prepared.code (i.prepared.link.trans j.prepared.link.symm)
  obtain ⟨a',b',log,m,fst,snd,left,right,hx,hy⟩ := suffix_exact
    (p.continueWith i r) (q.continueWith j z) (i.resume r) (j.resume z)
  refine ⟨a',b',(e ++ f) ++ log,?_,.run x i r fst left,.run y j z snd right,hx,hy⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n k) m

theorem serial_exact (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) (ra : ReturnSlot l a) (rb : ReturnSlot l b) :
    ∃ u v e, List.length e ≤ 21 + g.plan.workerCost + suffixBound + 8 ∧
      Serial base auth g msg dst a e u ∧ Serial base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v ∧
      ExactState l u ∧ ExactState l v := by
  obtain ⟨s,t,e,n,x,y,hx,hy⟩ := body_exact p q
  have left := x.exit p
  have right := y.exit q
  obtain ⟨f,k,i,j⟩ := leave_pair p q ra rb left right
  refine ⟨_,_,e ++ f,?_,.finish x i,.finish y j,left.outcome p ra,right.outcome q rb,?_,?_⟩
  · rw [List.length_append,k]
    exact Nat.add_le_add_right n _
  · obtain ⟨value,_,_,mem,_⟩ := return_effect s left.ready.live (left.target p ra)
    unfold ExactState
    rw [mem,value]
    exact hx
  · obtain ⟨value,_,_,mem,_⟩ := return_effect t right.ready.live (right.target q rb)
    unfold ExactState
    rw [mem,value]
    exact hy

#print axioms body_exact
#print axioms serial_exact

end Crypto.BlsHashToG2Point.X86_64.Stages
