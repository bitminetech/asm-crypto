import Proofs.BlsFastAggregateVerifyCached.X86CoreReturn
import Proofs.BlsFastAggregateVerifyCached.Selected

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

structure Same (l : Layout) (a b : Cpu) : Prop where
  sp : a.regs.get .rsp = b.regs.get .rsp
  key : Selected (l.table.keyAt (memory a)) (l.table.keyAt (memory b)) l.table.count l.table.indices
  hits : SameHits (l.table.keyAt (memory a)) l.table.count l.table.indices
    (l.table.entryAt (memory a)) (l.table.entryAt (memory b))
  sig : BlsCoreVerifyPoint.wire (l.core (stack a)) (memory a) =
    BlsCoreVerifyPoint.wire (l.core (stack b)) (memory b)

structure Setup (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (auth : Authority) (g : l.fits → Grant l.hash ctx top) (a : Cpu) : Prop where
  entry : Entry l msg dst base hasADX auth a
  direction : a.flags.df = false
  listing : l.fits → Listing l msg dst base hasADX auth a
  loop : l.fits → l.table.indices ≠ [] → ScanAccess l msg dst base hasADX auth a
  valid : l.fits → l.table.indices ≠ [] → ValidCache l.table.count (l.table.entryAt (memory a))
  core : ∀ (fit : l.fits) {s t keys c n point}, Checking l msg base hasADX a n keys c point s t →
    BlsCoreVerifyPoint.X86_64.Stages.CachedResources (l.core (stack a)) msg dst (CallSite.core.target hasADX base) auth (g fit) t

theorem Setup.core_pair (p : Setup l msg dst base auth g a) (p₂ : Setup l msg dst base auth g b) (pub : Same l a b)
    (fit : l.fits) {x y : Cpu} {m : Nat}
    (z : Checking l msg base hasADX a n keys c point s t) (other : Checking l msg base hasADX b m keys d point x y) :
    ∃ e u v, List.length e ≤ BlsCoreVerifyPoint.X86_64.Stages.instructionBound (g fit) ∧
      BlsCoreVerifyPoint.X86_64.Stages.Journey (l := l.core (stack a)) (CallSite.core.target hasADX base) auth (g fit) msg dst t e u ∧ BlsCoreVerifyPoint.X86_64.Stages.Journey (l := l.core (stack b)) (CallSite.core.target hasADX base) auth (g fit) msg dst y e v ∧
      BlsCoreVerifyPoint.X86_64.Stages.Outcome (l.core (stack a)) t u ∧
      BlsCoreVerifyPoint.X86_64.Stages.Outcome (l.core (stack b)) y v := by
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

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
