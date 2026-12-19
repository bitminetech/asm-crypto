import Proofs.BlsCoreVerifyPoint.X86Setup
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

def negateLimit : Nat := 79 + 6 + Crypto.Kzg.G1Fft.X86_64.Session.Neg.cost

noncomputable def pointLimit (g : Grant l.hash ctx top) : Nat := 6 + hashCost g + 2

def pairLimit : Nat := 159 + 6 + Crypto.BlsPairingCheck.X86_64.instructionBound 2

theorem Setup.negate_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (hs : Progress l msg base a s 87) (ht : Progress l msg base b t 87)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ negateLimit ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      Negated l msg base a u ∧ Negated l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,x,y⟩ := key_pair p.entry q.entry p.materials q.materials hs ht ok ok' pub.sp
  obtain ⟨f,h,u,v,m,k,r,w,lft,rgt,one,two⟩ := p.entry.negate q.entry x y
    (p.negate (x.launch p.entry).arrived) (q.negate (y.launch q.entry).arrived) pub.sp
  refine ⟨e ++ f ++ h,u,v,?_,
    .append (.append (.wrapper i) (.wrapper r)) (.negate p.topEq (x.launch p.entry).arrived.landing lft),
    .append (.append (.wrapper j) (.wrapper w)) (.negate q.topEq (y.launch q.entry).arrived.landing rgt),one,two⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add n m) k

theorem Setup.hash_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    : ∃ e u v, List.length e ≤ pointLimit g ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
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

theorem Setup.check_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (x : ToGenerator l msg base a s) (y : ToGenerator l msg base b t)
    : ∃ e u v, List.length e ≤ pairLimit ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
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

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
