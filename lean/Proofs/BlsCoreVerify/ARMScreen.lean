import Proofs.BlsCoreVerify.ARMSetup
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerify.Image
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

def parseLimit : Nat := 20 + Crypto.BlsG2Uncompress.ARM64.pairedBound + 2

def groupLimit : Nat := 6 + Crypto.BlsG2InSubgroup.ARM64.stepsBound + 2

def validationLimit : Nat := 6 + Crypto.BlsKeyValidatePoint.ARM64.instructionBound + 2

theorem Setup.parse_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    : ∃ e u v, List.length e ≤ parseLimit ∧
      Journey base g msg dst a e u ∧ Journey base g msg dst b e v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,one,two⟩ :=
    p.entry.parse q.entry p.parse q.parse pub.sp pub.sig
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.parse lft)) (.wrapper r),
    .append (.append (.wrapper j) (.parse rgt)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.group_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ groupLimit ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,one,two⟩ :=
    p.entry.group q.entry hs ht ok ok' (p.group_site hs) (q.group_site ht) pub.sp pub.sig
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.group lft)) (.wrapper r),
    .append (.append (.wrapper j) (.group rgt)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) (Nat.le_of_eq k)

theorem Setup.key_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.validate.start) (ht : Progress l msg base b t CallSite.validate.start)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ validationLimit ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AfterKey l msg base a u (keyAccepted l a) ∧ AfterKey l msg base b v (keyAccepted l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,one,two⟩ :=
    p.entry.validate q.entry hs ht ok ok' (p.key_site hs) (q.key_site ht) pub.sp pub.key
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.validate lft)) (.wrapper r),
    .append (.append (.wrapper j) (.validate rgt)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

#print axioms Setup.key_pair
#print axioms Setup.parse_pair
#print axioms Setup.group_pair

end Crypto.BlsCoreVerify.ARM64.Stages
