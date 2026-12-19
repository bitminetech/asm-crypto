import Proofs.BlsCoreVerify.X86Setup
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerify.Image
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

def parseLimit (fast : Bool) : Nat := 19 + Crypto.BlsG2Uncompress.X86_64.instructionBound fast + 2

def groupLimit (fast : Bool) : Nat := 6 + groupBound fast + 2

def validationLimit (fast : Bool) : Nat := 6 + Crypto.BlsKeyValidatePoint.X86_64.instructionBound fast + 2

theorem Setup.parse_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    : ∃ e u v, List.length e ≤ parseLimit hasADX ∧
      Journey base auth g msg dst a e u ∧ Journey base auth g msg dst b e v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,one,two⟩ :=
    p.entry.parse q.entry p.parse q.parse pub.sp pub.sig
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.parse p.topEq p.entry.launched.1 lft)) (.wrapper r),
    .append (.append (.wrapper j) (.parse q.topEq q.entry.launched.1 rgt)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.group_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ groupLimit hasADX ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,one,two⟩ :=
    p.entry.group q.entry hs ht ok ok' (p.group_site hs) (q.group_site ht) pub.sp pub.sig
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.group p.topEq (hs.arrive p.entry .group).1.landing lft)) (.wrapper r),
    .append (.append (.wrapper j) (.group q.topEq (ht.arrive q.entry .group).1.landing rgt)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) (Nat.le_of_eq k)

theorem Setup.key_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.validate.start) (ht : Progress l msg base b t CallSite.validate.start)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ validationLimit hasADX ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      AfterKey l msg base a u (keyAccepted l a) ∧ AfterKey l msg base b v (keyAccepted l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,one,two⟩ :=
    p.entry.validate q.entry hs ht ok ok' (p.key_site hs) (q.key_site ht) pub.sp pub.key
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.validate p.topEq (hs.arrive p.entry .validate).1.landing lft)) (.wrapper r),
    .append (.append (.wrapper j) (.validate q.topEq (ht.arrive q.entry .validate).1.landing rgt)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

#print axioms Setup.key_pair
#print axioms Setup.parse_pair
#print axioms Setup.group_pair

end Crypto.BlsCoreVerify.X86_64.Stages
