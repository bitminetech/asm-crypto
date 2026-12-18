import Proofs.BlsHashToG2Point.X86Outcome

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

inductive Serial (base : BitVec 64) (auth : Authority) (g : Grant l c top) (msg : Input l l.msg) (dst : Input l l.dst) :
    Cpu → List Event → Cpu → Prop where
  | finish {a s t e f} (body : Body base auth g msg dst a e s)
      (release : Path l base top auth s f t) : Serial base auth g msg dst a (e ++ f) t

theorem serial_pair (p : Initial base auth g msg dst a) (q : Initial base auth g msg dst b) (ra : ReturnSlot l a) (rb : ReturnSlot l b) :
    ∃ u v e, List.length e ≤ 21 + g.plan.workerCost + suffixBound + 8 ∧
      Serial base auth g msg dst a e u ∧ Serial base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨s,t,e,n,x,y⟩ := body_pair p q
  have left := x.exit p
  have right := y.exit q
  obtain ⟨f,k,i,j⟩ := leave_pair p q ra rb left right
  refine ⟨_,_,e ++ f,?_,.finish x i,.finish y j,left.outcome p ra,right.outcome q rb⟩
  rw [List.length_append,k]
  exact Nat.add_le_add_right n _

#print axioms serial_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
