import Proofs.BlsFastAggregateVerifyCached.ARMCoreReturn
import Proofs.BlsFastAggregateVerifyCached.Selected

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

structure Same (l : Layout) (a b : State) : Prop where
  sp : a.sp = b.sp
  link : a.readReg64 .lr = b.readReg64 .lr
  key : Selected (l.table.keyAt (memory a)) (l.table.keyAt (memory b)) l.table.count l.table.indices
  hits : SameHits (l.table.keyAt (memory a)) l.table.count l.table.indices
    (l.table.entryAt (memory a)) (l.table.entryAt (memory b))
  sig : BlsCoreVerifyPoint.wire (l.core (stack a)) (memory a) =
    BlsCoreVerifyPoint.wire (l.core (stack b)) (memory b)

structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (g : l.fits → Grant l.hash ctx top) (a : State) : Prop where
  entry : Entry l msg dst base a
  listing : l.fits → Listing l msg dst base a
  loop : l.fits → l.table.indices ≠ [] → ScanAccess l msg dst base ctx.image.fast a
  valid : l.fits → l.table.indices ≠ [] → ValidCache l.table.count (l.table.entryAt (memory a))
  core : ∀ (fit : l.fits) {s t keys c n point}, Checking l msg base ctx.image.fast a n keys c point s t →
    BlsCoreVerifyPoint.ARM64.Stages.CachedResources (l.core (stack a)) msg dst (base + BitVec.ofInt 64 CallSite.core.delta) (g fit) t

theorem Setup.core_pair (p : Setup l msg dst base g a) (p₂ : Setup l msg dst base g b) (pub : Same l a b)
    (fit : l.fits) {x y : State} {m : Nat}
    (z : Checking l msg base ctx.image.fast a n keys c point s t) (other : Checking l msg base ctx.image.fast b m keys d point x y) :
    ∃ e u v, List.length e ≤ BlsCoreVerifyPoint.ARM64.Stages.instructionBound (g fit) ∧
      BlsCoreVerifyPoint.ARM64.Stages.Journey (l := l.core (stack a)) (base + BitVec.ofInt 64 CallSite.core.delta) (g fit) msg dst t e u ∧ BlsCoreVerifyPoint.ARM64.Stages.Journey (l := l.core (stack b)) (base + BitVec.ofInt 64 CallSite.core.delta) (g fit) msg dst y e v ∧
      BlsCoreVerifyPoint.ARM64.Stages.Outcome (l.core (stack a)) ctx.image.fast t u ∧
      BlsCoreVerifyPoint.ARM64.Stages.Outcome (l.core (stack b)) ctx.image.fast y v := by
  have left := z.core_setup p.entry.inputs fit p.entry.data (p.core fit z)
  have rightSide := other.core_setup p₂.entry.inputs fit p₂.entry.data (p₂.core fit other)
  have st : stack a = stack b := by unfold stack;rw [pub.sp]
  have pp := z.core_same p.entry.inputs p₂.entry.inputs other pub.sp pub.sig
  rw [← st] at rightSide
  obtain ⟨e,u,v,k,ra,rb,o₁,o₂⟩ := left.serial rightSide pp
  refine ⟨e,u,v,k,ra,?_,o₁,?_⟩
  · rw [← st];exact rb
  · rw [← st];exact o₂

#print axioms Setup.core_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
