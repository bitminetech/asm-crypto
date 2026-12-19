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

def negateLimit : Nat := 115 + 7 + Crypto.Kzg.G1Fft.RISCV64.Session.Neg.cost

noncomputable def pointLimit (g : Grant l.hash ctx top) : Nat := 7 + hashCost g + 2

def pairLimit : Nat := 232 + 7 + Crypto.BlsPairingCheck.RISCV64.instructionBound 2

theorem Setup.negate_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b)
    (hs : Progress l msg base a s 70) (ht : Progress l msg base b t 70)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ negateLimit ∧
      Journey base sc g msg dst s e u ∧ Journey base sc g msg dst t e v ∧
      Negated l msg base a u ∧ Negated l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,x,y⟩ := key_pair p.entry q.entry p.materials q.materials hs ht ok ok' pub.sp
  obtain ⟨f,h,u,v,m,k,r,w,lft,rgt,one,two⟩ := p.entry.negate q.entry x y
    (p.negate (x.launch p.entry).arrived) (q.negate (y.launch q.entry).arrived) pub.sp
  refine ⟨(nativeEvents e) ++ (nativeEvents f) ++ (nativeEvents h),u,v,?_,
    .append (.append (.wrapper (p.entry.image _ (hs.effect p.entry)) i) (.wrapper (p.entry.image _ (x.progress.effect p.entry)) r)) (.negate p.topEq (x.launch p.entry).arrived.landing lft),
    .append (.append (.wrapper (q.entry.image _ (ht.effect q.entry)) j) (.wrapper (q.entry.image _ (y.progress.effect q.entry)) w)) (.negate q.topEq (y.launch q.entry).arrived.landing rgt),one,two⟩
  simp only [List.length_append,nativeEvents,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.hash_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    : ∃ e u v, List.length e ≤ pointLimit g ∧
      Journey base sc g msg dst s e u ∧ Journey base sc g msg dst t e v ∧
      AfterHash l msg base a u (hashOK l) ∧ AfterHash l msg base b v (hashOK l) := by
  have a₁ := x.arrive p.entry
  have b₁ := y.arrive q.entry
  have ha := p.hash a₁.arrived
  have hb := q.hash b₁.arrived
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,ox,oy,ca,cb,one,two⟩ :=
    p.entry.hash q.entry x y ha hb p.ram pub.sp
  refine ⟨(nativeEvents e) ++ (nativeEvents f) ++ (nativeEvents h),u,v,?_,
    .append (.append (.wrapper (p.entry.image _ (x.progress.effect p.entry)) i) (.hash (a₁.initial p.entry ha) lft ox)) (.wrapper ca r),
    .append (.append (.wrapper (q.entry.image _ (y.progress.effect q.entry)) j) (.hash (b₁.initial q.entry hb) rgt oy)) (.wrapper cb w),one,two⟩
  simp only [List.length_append,nativeEvents,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.check_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b)
    (x : ToGenerator l msg base a s) (y : ToGenerator l msg base b t)
    : ∃ e u v, List.length e ≤ pairLimit ∧
      Journey base sc g msg dst s e u ∧ Journey base sc g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,z,d⟩ := generator_pair p.entry q.entry p.materials q.materials x y pub.sp
  have a₁ := (z.arrive p.entry).arrived
  have b₁ := (d.arrive q.entry).arrived
  obtain ⟨f,paired,u,v,m,k,r,w,lft,rgt,ox,oy,one,two⟩ := p.entry.pairing q.entry z d
    (p.pair a₁) (q.pair b₁) pub.key pub.sig pub.sp
  refine ⟨(nativeEvents e) ++ (nativeEvents f) ++ paired,u,v,?_,
    .append (.append (.wrapper (p.entry.image _ (x.progress.effect p.entry)) i) (.wrapper (p.entry.image _ (z.progress.effect p.entry)) r)) (.pairing a₁.landing.pc lft ox),
    .append (.append (.wrapper (q.entry.image _ (y.progress.effect q.entry)) j) (.wrapper (q.entry.image _ (d.progress.effect q.entry)) w)) (.pairing b₁.landing.pc rgt oy),one,two⟩
  simp only [List.length_append,nativeEvents,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add n m) k

#print axioms Setup.negate_pair
#print axioms Setup.hash_pair
#print axioms Setup.check_pair

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
