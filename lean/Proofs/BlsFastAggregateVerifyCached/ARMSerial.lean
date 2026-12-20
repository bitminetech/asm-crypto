import Proofs.BlsFastAggregateVerifyCached.ARMNonempty

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}


open Crypto.BlsXmd.ARM64 (Context)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}


open Classical in
noncomputable def instructionBound (g : l.fits → Grant l.hash ctx top) :=
  if fit : l.fits then loopBound l + (BlsCoreVerifyPoint.ARM64.Stages.instructionBound (g fit) + 57) else 36

theorem Setup.direct (_p : Setup l msg dst base g a) (_p₂ : Setup l msg dst base g b)
    {e u v} (ra : LinkedExecution (imageAt base) a e u) (rb : LinkedExecution (imageAt base) b e v)
    (oa : Outcome l ctx.image.fast a u) (ob : Outcome l ctx.image.fast b v) (le : List.length e ≤ instructionBound g) :
    ∃ e u v, Full base g msg dst a e u ∧ Full base g msg dst b e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ instructionBound g := by
  exact ⟨_,_,_,.wrapper ra,.wrapper rb,oa,ob,le⟩

theorem Setup.serial (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b)  :
    ∃ e u v, Full base g msg dst a e u ∧ Full base g msg dst b e v ∧
      Outcome l ctx.image.fast a u ∧ Outcome l ctx.image.fast b v ∧ List.length e ≤ instructionBound g := by
  by_cases fit : l.fits
  · by_cases empty : l.table.indices = []
    · obtain ⟨e,u,v,k,ra,rb,oa,ob⟩ :=
        (p.listing fit).empty (fast := ctx.image.fast) (p₂.listing fit) pub.sp fit empty pub.link
      apply p.direct p₂ ra rb oa ob
      rw [instructionBound,dif_pos fit]
      omega
    · rw [instructionBound,dif_pos fit]
      exact p.nonempty p₂ pub fit empty
  · obtain ⟨e,n,ra,rb⟩ := p.entry.begin_pair p₂.entry pub.sp
    obtain ⟨f,k,xa,xb,oa,ob⟩ := close_pair (fast := ctx.image.fast) p.entry p₂.entry
      (p.entry.reject fit) (p₂.entry.reject fit) pub.link pub.sp
    apply p.direct p₂ (ra.append xa) (rb.append xb) oa ob
    rw [instructionBound,dif_neg fit,List.length_append,n]
    omega

#print axioms Setup.direct
#print axioms Setup.serial

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
