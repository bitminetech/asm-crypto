import Proofs.BlsFastAggregateVerifyCached.RISCVPass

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


theorem Setup.after_scan (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) (pub : Same l a b) (env : CoreScope l msg base top sc ctx) (fit : l.fits) (more : l.table.indices ≠ []) {x y : Snapshot} (la : x.live sc) (lb : y.live sc) {m : Nat}
    (z : Screened l msg base a keys n (traversed l (memory a)) point x.cpu) (w : Screened l msg base b keys m (traversed l (memory b)) point y.cpu)
    (ok : accumulated l (memory a) = some point) (ok' : accumulated l (memory b) = some point) :
    ∃ e u v, Full left x e u ∧ Full right y e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ BlsCoreVerifyPoint.RISCV64.Stages.instructionBound (g fit) + 23 := by
  cases finite : point.isInfinity with
  | false => exact p.finite_pair p₂ pub env fit more la lb z w ok ok' finite
  | true =>
    obtain ⟨e,u,v,ra,rb,o₁,o₂,k⟩ := p.leave (left := left) (right := right) p₂ pub la lb
      (z.cancelled fit ok finite) (w.cancelled fit ok' finite)
    exact ⟨_,_,_,ra,rb,o₁,o₂,by omega⟩

theorem Setup.after_loop (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) (pub : Same l a b) (env : CoreScope l msg base top sc ctx) (fit : l.fits) (more : l.table.indices ≠ []) {x y : Snapshot} (la : x.live sc) (lb : y.live sc)
    (z : Finished l msg base a keys (accumulated l (memory a)) (traversed l (memory a)) x.cpu)
    (w : Finished l msg base b keys (accumulated l (memory b)) (traversed l (memory b)) y.cpu) :
    ∃ e u v, Full left x e u ∧ Full right y e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ BlsCoreVerifyPoint.RISCV64.Stages.instructionBound (g fit) + 57 := by
  have same : accumulated l (memory a) = accumulated l (memory b) := pub.key.aggregate_eq
  cases ok : accumulated l (memory a) with
  | none =>
    have ok' := same.symm.trans ok
    rw [ok] at z
    rw [ok'] at w
    obtain ⟨e,u,v,ra,rb,o₁,o₂,k⟩ := p.leave (left := left) (right := right) p₂ pub la lb
      (z.invalid fit ok) (w.invalid fit ok')
    exact ⟨_,_,_,ra,rb,o₁,o₂,by omega⟩
  | some point =>
    have ok' := same.symm.trans ok
    rw [ok] at z
    rw [ok'] at w
    have h := p.loop fit more
    have r := p₂.loop fit more
    obtain ⟨e,k,ra,rb,⟨n,za⟩,⟨m,zb⟩⟩ := h.pair r pub.sp z w
    have fx : Effect l (stack a) (memory a) (memory x.cpu) := by
      cases z with | sum _ _ data => exact data.effect
    have fy : Effect l (stack b) (memory b) (memory y.cpu) := by
      cases w with | sum _ _ data => exact data.effect
    obtain ⟨i,ri,ei⟩ := h.toLoopSite.realize left la fx ra
    obtain ⟨j,rj,ej⟩ := r.toLoopSite.realize right lb fy rb
    rw [← ei] at za
    rw [← ej] at zb
    obtain ⟨f,u,v,pa,pb,o₁,o₂,nf⟩ := p.after_scan (left := left) (right := right) p₂ pub env fit more
      ri.live rj.live za zb ok ok'
    refine ⟨_,_,_,ri.full.append pa,rj.full.append pb,o₁,o₂,?_⟩
    simp only [List.length_append,nativeEvents,List.length_map,k]
    omega

#print axioms Setup.after_scan
#print axioms Setup.after_loop

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
