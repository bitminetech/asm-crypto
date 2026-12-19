import Proofs.BlsCoreVerifyPoint.ARMBody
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

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Supply HashImage Initial Inputs)

variable {top : Address} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.ARM64.Stages (suffixBound serial_pair)

noncomputable def instructionBound (g : Grant l.hash ctx top) := bodyLimit g + 8

/-- Both executions return along the same instruction trace, including every called routine. -/
theorem Setup.serial (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g ∧
      Journey base g msg dst a e u ∧ Journey base g msg dst b e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v := by
  obtain ⟨e,s,t,n,x,y,left,right⟩ := p.body_pair q pub
  obtain ⟨f,k,i,j,ox,oy⟩ := close_pair p.entry q.entry left right x.fixed y.fixed pub.link pub.sp
  refine ⟨e ++ f,_,_,?_,x.append (.wrapper i),y.append (.wrapper j),ox,oy⟩
  rw [List.length_append,k]
  exact Nat.add_le_add_right n _

#print axioms Setup.serial

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
