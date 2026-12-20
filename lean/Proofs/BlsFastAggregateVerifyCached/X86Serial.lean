import Proofs.BlsFastAggregateVerifyCached.X86Nonempty

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}


open Classical in
noncomputable def instructionBound (g : l.fits → Grant l.hash ctx top) :=
  if fit : l.fits then loopBound hasADX l + (BlsCoreVerifyPoint.X86_64.Stages.instructionBound (g fit) + 57) else 36

theorem Setup.direct (_p : Setup l msg dst base auth g a) (_p₂ : Setup l msg dst base auth g b)
    {e u v} (ra : LinkedReplay (profileWrapperFamily hasADX base) auth a e u) (rb : LinkedReplay (profileWrapperFamily hasADX base) auth b e v)
    (oa : Outcome l a u) (ob : Outcome l b v) (le : List.length e ≤ instructionBound g) :
    ∃ e u v, Full base auth g msg dst a e u ∧ Full base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v ∧ List.length e ≤ instructionBound g := by
  exact ⟨_,_,_,.wrapper (.wrapper ra),.wrapper (.wrapper rb),oa,ob,le⟩

theorem Setup.serial (p : Setup l msg dst base auth g a) (p₂ : Setup l msg dst base auth g b) (pub : Same l a b)  :
    ∃ e u v, Full base auth g msg dst a e u ∧ Full base auth g msg dst b e v ∧
      Outcome l a u ∧ Outcome l b v ∧ List.length e ≤ instructionBound g := by
  by_cases fit : l.fits
  · by_cases empty : l.table.indices = []
    · obtain ⟨e,u,v,k,ra,rb,oa,ob⟩ :=
        (p.listing fit).empty (p₂.listing fit) pub.sp fit empty
      apply p.direct p₂ ra rb oa ob
      rw [instructionBound,dif_pos fit]
      omega
    · rw [instructionBound,dif_pos fit]
      exact p.nonempty p₂ pub fit empty
  · obtain ⟨e,n,ra,rb⟩ := p.entry.begin_pair p₂.entry pub.sp
    obtain ⟨f,k,xa,xb,oa,ob⟩ := close_pair p.entry p₂.entry
      (p.entry.reject fit) (p₂.entry.reject fit) pub.sp
    apply p.direct p₂ (ra.append xa) (rb.append xb) oa ob
    rw [instructionBound,dif_neg fit,List.length_append,n]
    omega

#print axioms Setup.direct
#print axioms Setup.serial

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
