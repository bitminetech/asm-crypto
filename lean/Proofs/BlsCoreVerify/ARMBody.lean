import Proofs.BlsCoreVerify.ARMScreen
import Proofs.BlsCoreVerify.ARMTail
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

noncomputable def hashLimit (g : Grant l.hash ctx top) := pointLimit g + pairLimit
noncomputable def successLimit (g : Grant l.hash ctx top) := negateLimit + hashLimit g
noncomputable def validatedLimit (g : Grant l.hash ctx top) := validationLimit + successLimit g
noncomputable def parsedLimit (g : Grant l.hash ctx top) := groupLimit + validatedLimit g
noncomputable def bodyLimit (g : Grant l.hash ctx top) := parseLimit + parsedLimit g

theorem Setup.after_negate (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (x : Negated l msg base a s) (y : Negated l msg base b t)
    : ∃ e u v, List.length e ≤ hashLimit g ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.hash_pair q pub x y
  by_cases accept : hashOK l = true
  · rw [AfterHash,if_pos accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.check_pair q pub left right
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩
  · rw [AfterHash,if_neg accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩

theorem Setup.after_key (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (x : ValidatedKey l msg base a s) (y : ValidatedKey l msg base b t)
    : ∃ e u v, List.length e ≤ successLimit g ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.negate_pair q pub x y
  obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_negate q pub left right
  exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
    i.append r,j.append w,a₁,b₁⟩

theorem Setup.after_group (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (hs : Progress l msg base a s 92) (ht : Progress l msg base b t 92)
    (ok : Checked l (wire l (memory a)) (memory s)) (ok' : Checked l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ validatedLimit g ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.key_pair q pub hs ht ok ok'
  by_cases accept : keyAccepted l a = true
  · rw [AfterKey,if_pos accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_key q pub left right
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩
  · rw [AfterKey,if_neg accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩

theorem Setup.after_parse (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    (hs : Progress l msg base a s CallSite.group.start) (ht : Progress l msg base b t CallSite.group.start)
    (ok : Parsed l (wire l (memory a)) (memory s)) (ok' : Parsed l (wire l (memory b)) (memory t))
    : ∃ e u v, List.length e ≤ parsedLimit g ∧
      Journey base g msg dst s e u ∧ Journey base g msg dst t e v ∧
      AtExit l msg base a u ∧ AtExit l msg base b v := by
  obtain ⟨e,sa,sb,n,i,j,left,right⟩ := p.group_pair q pub hs ht ok ok'
  by_cases accept : predicateWord l a = 0
  · rw [AfterGroup,if_pos accept] at left right
    exact ⟨e,sa,sb,Nat.le_trans n (Nat.le_add_right _ _),i,j,left,right⟩
  · rw [AfterGroup,if_neg accept] at left right
    obtain ⟨f,u,v,m,r,w,a₁,b₁⟩ := p.after_group q pub left.1 right.1 left.2 right.2
    exact ⟨e ++ f,u,v,by rw [List.length_append];exact Nat.add_le_add n m,
      i.append r,j.append w,a₁,b₁⟩

theorem Setup.body_pair (p : Setup l msg dst base g a) (q : Setup l msg dst base g b) (pub : Same l a b)
    : ∃ e u v, List.length e ≤ bodyLimit g ∧
      Journey base g msg dst a e u ∧ Journey base g msg dst b e v ∧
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

end Crypto.BlsCoreVerify.ARM64.Stages
