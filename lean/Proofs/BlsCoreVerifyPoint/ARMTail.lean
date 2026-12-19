import Proofs.BlsCoreVerifyPoint.ARMSetup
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

def negateLimit : Nat := 25 + 6 + Crypto.Kzg.G1Fft.ARM64.Session.Neg.cost

noncomputable def pointLimit (g : Grant l.hash ctx top) : Nat := 6 + hashCost g + 2

def pairLimit : Nat := 52 + 6 + Crypto.BlsPairingCheck.ARM64.instructionBound 2

theorem Setup.negate_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (hs : Progress l msg base a s 92) (ht : Progress l msg base b t 92)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ negateLimit ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      Negated l msg base a u ∧ Negated l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,x,y⟩ := key_pair p.entry q.entry p.materials q.materials hs ht ok ok' pub.sp
  obtain ⟨f,h,u,v,m,k,r,w,lft,rgt,one,two⟩ := p.entry.negate q.entry x y
    (p.negate (x.launch p.entry).arrived) (q.negate (y.launch q.entry).arrived) pub.sp
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.wrapper r)) (.negate lft),
    .append (.append (.wrapper j) (.wrapper w)) (.negate rgt),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.hash_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    : ∃ e u v, List.length e ≤ pointLimit g ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AfterHash l msg base a u (hashOK l) ∧ AfterHash l msg base b v (hashOK l) := by
  have a₁ := x.arrive p.entry
  have b₁ := y.arrive q.entry
  have ha := p.hash a₁.arrived
  have hb := q.hash b₁.arrived
  obtain ⟨e,f,h,sa,sb,u,v,n,m,k,i,j,lft,rgt,r,w,ox,oy,one,two⟩ :=
    p.entry.hash q.entry x y ha hb pub.sp
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.hash (a₁.initial p.entry ha) lft ox)) (.wrapper r),
    .append (.append (.wrapper j) (.hash (b₁.initial q.entry hb) rgt oy)) (.wrapper w),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.check_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (x : ToGenerator l msg base a s) (y : ToGenerator l msg base b t)
    : ∃ e u v, List.length e ≤ pairLimit ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,z,d⟩ := generator_pair p.entry q.entry p.materials q.materials x y pub.sp
  have a₁ := (z.arrive p.entry).arrived
  have b₁ := (d.arrive q.entry).arrived
  obtain ⟨f,paired,u,v,m,k,r,w,lft,rgt,ox,oy,one,two⟩ := p.entry.pairing q.entry z d
    (p.pair a₁) (q.pair b₁) pub.key pub.sig pub.sp
  refine ⟨e ++ f ++ paired,u,v,?_,
    .append (.append (.wrapper i) (.wrapper r)) (.pairing a₁.landing.pc lft ox),
    .append (.append (.wrapper j) (.wrapper w)) (.pairing b₁.landing.pc rgt oy),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

#print axioms Setup.negate_pair
#print axioms Setup.hash_pair
#print axioms Setup.check_pair

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
