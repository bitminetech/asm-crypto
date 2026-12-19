import Proofs.BlsCoreVerify.RISCVKeyReturn
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)


open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsKeyValidatePoint.RISCV64 (scopeAt fullStack callerInput callerOutput)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point (savedAt)
variable {sc : BorrowScope} {ctx : Ambient sc} {i : Nat} {m n : Machine} {x y u v : CPU}
  {e : Trace} {log : Log} {top : Addr} {c : Context} {g : Grant l.hash c top}

def beforeLimit := parseLimit + (groupLimit + 7)

def BeforeValidation (l : Layout) (msg : Input l.hash l.msg) (base : Addr) (a b s t : CPU) :=
  (AtExit l msg base a s ∧ AtExit l msg base b t) ∨
  (AtKey l msg base a s ∧ AtKey l msg base b t)

theorem Setup.before_key (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b) :
    ∃ e u v, List.length e ≤ beforeLimit ∧
      Journey base sc g msg dst a e u ∧ Journey base sc g msg dst b e v ∧
      BeforeValidation l msg base a b u v := by
  obtain ⟨e,sa,sb,n,first,second,left,right⟩ := p.parse_pair q pub
  by_cases decoded : parseOK l a = true
  · rw [AfterParse,if_pos decoded] at left right
    obtain ⟨f,u,v,k,one,two,lft,rgt⟩ := p.group_pair q pub left.1 right.1 left.2 right.2
    by_cases rejected : predicateWord l a = 0
    · rw [AfterGroup,if_pos rejected] at lft rgt
      exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n (k.trans (Nat.le_add_right _ _)),
        first.append one,second.append two,.inl ⟨lft,rgt⟩⟩
    · rw [AfterGroup,if_neg rejected] at lft rgt
      have hs : Progress l msg base a u CallSite.validate.start := lft.1
      have ht : Progress l msg base b v CallSite.validate.start := rgt.1
      obtain ⟨h,j,leftJump,rightJump⟩ := hs.jump_pair p.entry q.entry .validate ht pub.sp
      obtain ⟨la,lc⟩ := arrive_key p.entry hs lft.2
      obtain ⟨ra,rc⟩ := arrive_key q.entry ht rgt.2
      refine ⟨e ++ (f ++ nativeEvents h),_,_,?_,
        first.append (one.append (.wrapper (p.entry.image _ (hs.effect p.entry)) leftJump)),
        second.append (two.append (.wrapper (q.entry.image _ (ht.effect q.entry)) rightJump)),
        .inr ⟨⟨la,lc⟩,⟨ra,rc⟩⟩⟩
      simp only [List.length_append,nativeEvents,List.length_map]
      exact Nat.add_le_add n (Nat.add_le_add k j)
  · rw [AfterParse,if_neg decoded] at left right
    exact ⟨e,sa,sb,n.trans (Nat.le_add_right _ _),first,second,.inl ⟨left,right⟩⟩

theorem Setup.route_key (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b) (pub : Same l a b)
    (h : KeyDecision l msg base a s) (k : KeyDecision l msg base b t) :
    ∃ e u v, List.length e ≤ 2 + successLimit g ∧
      Journey base sc g msg dst s e u ∧ Journey base sc g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := key_routes p.entry q.entry h k pub.key
  have first : Journey base sc g msg dst s (nativeEvents e) sa :=
    .wrapper (p.entry.image _ (h.progress.effect p.entry)) i
  have second : Journey base sc g msg dst t (nativeEvents e) sb :=
    .wrapper (q.entry.image _ (k.progress.effect q.entry)) j
  have bound : (nativeEvents e).length ≤ 2 := by rw [nativeEvents,List.length_map];exact n
  by_cases ok : keyAccepted l a = true
  · rw [AfterKey,if_pos ok] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_key q pub left right
    exact ⟨nativeEvents e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add bound m,
      first.append r,second.append w,a₁,b₁⟩
  · rw [AfterKey,if_neg ok] at left right
    exact ⟨nativeEvents e,sa,sb,bound.trans (Nat.le_add_right _ _),first,second,left,right⟩

#print axioms Setup.before_key
#print axioms Setup.route_key

end Crypto.BlsCoreVerify.RISCV64.Stages
