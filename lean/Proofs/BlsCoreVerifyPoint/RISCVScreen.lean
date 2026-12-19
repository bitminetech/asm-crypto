import Proofs.BlsCoreVerifyPoint.RISCVSetup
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

def parseLimit : Nat := 27 + Crypto.BlsG2Uncompress.RISCV64.instructionBound + 2

def groupLimit : Nat := 7 + Crypto.BlsG2InSubgroup.RISCV64.stepsBound + 2

theorem Setup.parse_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b)
    : ∃ e u v, List.length e ≤ parseLimit ∧
      Journey base sc g msg dst a e u ∧ Journey base sc g msg dst b e v ∧
      AfterParse l msg base a u (parseOK l a) ∧ AfterParse l msg base b v (parseOK l a) := by
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,ca,cb,one,two⟩ :=
    p.entry.parse q.entry p.parse q.parse pub.sp pub.sig
  refine ⟨(nativeEvents e) ++ (nativeEvents f) ++ (nativeEvents h),u,v,?_,
    .append (.append (.wrapper (p.entry.image _ (.refl _ _ _)) i) (.parse p.topEq p.entry.launched.1 lft)) (.wrapper ca r),
    .append (.append (.wrapper (q.entry.image _ (.refl _ _ _)) j) (.parse q.topEq q.entry.launched.1 rgt)) (.wrapper cb w),one,two⟩
  simp only [List.length_append,nativeEvents,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.group_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ groupLimit ∧
      Journey base sc g msg dst s e u ∧ Journey base sc g msg dst t e v ∧
      AfterGroup l msg base a u (predicateWord l a) ∧ AfterGroup l msg base b v (predicateWord l a) := by
  obtain ⟨env⟩ := p.board (arrive_group p.entry hs ok).1 (arrive_group p.entry hs ok).2
  obtain ⟨env'⟩ := q.board (arrive_group q.entry ht ok').1 (arrive_group q.entry ht ok').2
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,ca,cb,one,two⟩ :=
    p.entry.group q.entry hs ht ok ok' (p.group_site hs) (q.group_site ht) env env' pub.sp pub.sig
  refine ⟨(nativeEvents e) ++ (nativeEvents f) ++ (nativeEvents h),u,v,?_,
    .append (.append (.wrapper (p.entry.image _ (hs.effect p.entry)) i) (.group p.topEq (hs.arrive p.entry .group).1.landing lft)) (.wrapper ca r),
    .append (.append (.wrapper (q.entry.image _ (ht.effect q.entry)) j) (.group q.topEq (ht.arrive q.entry .group).1.landing rgt)) (.wrapper cb w),one,two⟩
  simp only [List.length_append,nativeEvents,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add n m) (Nat.le_of_eq k)

#print axioms Setup.parse_pair
#print axioms Setup.group_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
