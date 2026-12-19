import Proofs.BlsCoreVerifyPoint.RISCVBody
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice_valid)
open Crypto.BlsMillerLoop (flip)
open Crypto.BlsHashToG2Point (Footprint savedAt)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Supply HashImage Initial Inputs CofactorSpace)

variable {top : Addr} {ctx : Context} {g : Grant l.hash ctx top} {sc : BorrowScope}

open Crypto.BlsHashToG2Point.RISCV64.Stages (suffixBound serial_pair)

open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents)

noncomputable def instructionBound (g : Grant l.hash ctx top) := bodyLimit g + 15

/-- Both executions return along the same instruction trace, including every called routine. -/
theorem Setup.serial (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b) :
    ∃ e u v, List.length e ≤ instructionBound g ∧
      Journey base sc g msg dst a e u ∧ Journey base sc g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v := by
  obtain ⟨e,s,t,n,x,y,left,right⟩ := p.body_pair q pub
  obtain ⟨f,k,i,j,ox,oy⟩ := close_pair p.entry q.entry left right x.fixed y.fixed pub.sp
  refine ⟨e ++ (nativeEvents f),_,_,?_,x.append (.wrapper (p.entry.image _ (left.1.effect p.entry)) i),y.append (.wrapper (q.entry.image _ (right.1.effect q.entry)) j),ox,oy⟩
  rw [List.length_append,nativeEvents,List.length_map,k]
  exact Nat.add_le_add_right n _

#print axioms Setup.serial

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
