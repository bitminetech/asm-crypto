import Proofs.BlsCoreVerify.X86Screen
import Proofs.BlsCoreVerify.X86Tail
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

noncomputable def hashLimit (g : Grant l.hash ctx top) := pointLimit g + pairLimit
noncomputable def successLimit (g : Grant l.hash ctx top) := negateLimit + hashLimit g
noncomputable def validatedLimit (g : Grant l.hash ctx top) := validationLimit hasADX + successLimit g
noncomputable def parsedLimit (g : Grant l.hash ctx top) := groupLimit hasADX + validatedLimit g
noncomputable def bodyLimit (g : Grant l.hash ctx top) := parseLimit hasADX + parsedLimit g

theorem Setup.after_negate (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    : ∃ e u v, List.length e ≤ hashLimit g ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.hash_pair q pub x y
  by_cases accept : hashOK l = true
  · rw [AfterHash,if_pos accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.check_pair q pub left right
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩
  · rw [AfterHash,if_neg accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩

theorem Setup.after_key (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (x : ValidatedKey l msg base a s) (y : ValidatedKey l msg base b t)
    : ∃ e u v, List.length e ≤ successLimit g ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.negate_pair q pub x y
  obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_negate q pub left right
  exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    i.append r,j.append w,a₁,b₁⟩

theorem Setup.after_group (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (hs : Progress l msg base a s 87) (ht : Progress l msg base b t 87)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ validatedLimit g ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.key_pair q pub hs ht ok ok'
  by_cases accept : keyAccepted l a = true
  · rw [AfterKey,if_pos accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_key q pub left right
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩
  · rw [AfterKey,if_neg accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩

theorem Setup.after_parse (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ parsedLimit g ∧
      Journey base auth g msg dst s e u ∧ Journey base auth g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.group_pair q pub hs ht ok ok'
  by_cases accept : predicateWord l a = 0
  · rw [AfterGroup,if_pos accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩
  · rw [AfterGroup,if_neg accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_group q pub left.1 right.1 left.2 right.2
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩

theorem Setup.body_pair (p : Setup l msg dst base auth g a) (q : Setup l msg dst base auth g b) (pub : Same l a b)
    : ∃ e u v, List.length e ≤ bodyLimit g ∧
      Journey base auth g msg dst a e u ∧ Journey base auth g msg dst b e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.parse_pair q pub
  by_cases accept : parseOK l a = true
  · rw [AfterParse,if_pos accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_parse q pub left.1 right.1 left.2 right.2
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩
  · rw [AfterParse,if_neg accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩

#print axioms Setup.after_negate
#print axioms Setup.after_key
#print axioms Setup.after_group
#print axioms Setup.after_parse
#print axioms Setup.body_pair

end Crypto.BlsCoreVerify.X86_64.Stages
