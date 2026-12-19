import Proofs.BlsCoreVerifyPoint.X86Body
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.X86_64 (Context rd wr)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsHashToG2Point.X86_64.Stages (Supply HashImage Initial Inputs ReturnSlot callerLink)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

variable {top : Val} {ctx : Context} {g : Grant l.hash ctx top}

open Crypto.BlsHashToG2Point.X86_64.Stages (suffixBound serial_pair)

noncomputable def instructionBound (g : Grant l.hash ctx top) := bodyLimit g + 8

/-- Both executions return along the same instruction trace, including every called routine. -/
theorem Setup.serial (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g ∧
      Journey base auth g msg dst a e u ∧ Journey base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,s,t,n,x,y,left,right⟩ := p.body_pair q pub
  obtain ⟨f,k,i,j,ox,oy⟩ := close_pair p.entry q.entry left right pub.sp
  refine ⟨e ++ f,_,_,?_,x.append (.wrapper i),y.append (.wrapper j),ox,oy⟩
  rw [List.length_append,k]
  exact Nat.add_le_add_right n _

#print axioms Setup.serial

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
