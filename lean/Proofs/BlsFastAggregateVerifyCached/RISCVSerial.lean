import Proofs.BlsFastAggregateVerifyCached.RISCVNonempty

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Shift
variable {q : G1 Fp}

open Crypto.Baseline (BorrowScope)
variable {sc : BorrowScope}

open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Address} {ctx : Context} {g : l.fits → Grant l.hash ctx top}

open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed Log Realized Scheduled ValidationImage)
variable {left right : Ambient sc}


open Classical in
noncomputable def instructionBound (g : l.fits → Grant l.hash ctx top) :=
  if fit : l.fits then loopBound l + (BlsCoreVerifyPoint.RISCV64.Stages.instructionBound (g fit) + 57) else 36

theorem Setup.direct (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) {ma mb : Machine}
    (la : (initialSnapshot ma a).live sc) (lb : (initialSnapshot mb b).live sc)
    {e u v} (ra : Replay base a e u) (rb : Replay base b e v)
    (oa : Outcome l a u) (ob : Outcome l b v) (le : List.length e ≤ instructionBound g) :
    ∃ e u v, Full left (initialSnapshot ma a) e u ∧ Full right (initialSnapshot mb b) e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ instructionBound g := by
  have self (t : CPU) : Effect l (stack t) (memory t) (memory t) :=
    ⟨.refl _,fun _ _ _ _ _ => rfl⟩
  obtain ⟨x,rx,eq⟩ := Segment.realize (ctx := left) la (p.access.realize (p.entry.image a (self a)) ra)
  obtain ⟨y,ry,eq'⟩ := Segment.realize (ctx := right) lb (p₂.access.realize (p₂.entry.image b (self b)) rb)
  exact ⟨_,x,y,rx.full,ry.full,eq.symm ▸ oa,eq'.symm ▸ ob,by simpa only [nativeEvents,List.length_map] using le⟩

theorem Setup.serial (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) (pub : Same l a b) (env : CoreScope l msg base top sc ctx) {ma mb : Machine}
    (la : (initialSnapshot ma a).live sc) (lb : (initialSnapshot mb b).live sc) :
    ∃ e u v, Full left (initialSnapshot ma a) e u ∧ Full right (initialSnapshot mb b) e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ instructionBound g := by
  by_cases fit : l.fits
  · by_cases empty : l.table.indices = []
    · obtain ⟨e,u,v,k,ra,rb,oa,ob⟩ :=
        (p.listing fit).empty (p₂.listing fit) pub.sp fit empty
      apply p.direct p₂ la lb ra rb oa ob
      rw [instructionBound,dif_pos fit]
      omega
    · rw [instructionBound,dif_pos fit]
      exact p.nonempty p₂ pub env fit empty la lb
  · obtain ⟨e,n,ra,rb⟩ := p.entry.begin_pair p₂.entry pub.sp
    obtain ⟨f,k,xa,xb,oa,ob⟩ := close_pair p.entry p₂.entry
      (p.entry.reject fit) (p₂.entry.reject fit) pub.sp
    apply p.direct p₂ la lb (ra.append xa) (rb.append xb) oa ob
    rw [instructionBound,dif_neg fit,List.length_append,n]
    omega

#print axioms Setup.direct
#print axioms Setup.serial

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
