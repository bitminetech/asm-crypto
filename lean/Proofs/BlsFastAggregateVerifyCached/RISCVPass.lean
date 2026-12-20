import Proofs.BlsFastAggregateVerifyCached.RISCVFull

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


theorem Setup.leave (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) (pub : Same l a b) {x y : Snapshot} (la : x.live sc) (lb : y.live sc)
    (z : Ready l base false a x.cpu) (w : Ready l base false b y.cpu) :
    ∃ e u v, Full left x e u ∧ Full right y e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ 17 := by
  obtain ⟨e,len,ra,rb,o₁,o₂⟩ := close_pair p.entry p₂.entry z w pub.sp
  obtain ⟨u,rx,eq⟩ := Segment.realize (ctx := left) la
    ((p.access.keep z.answer.effect.access.1).realize (p.entry.image _ z.answer.effect) ra)
  obtain ⟨v,ry,eq'⟩ := Segment.realize (ctx := right) lb
    ((p₂.access.keep w.answer.effect.access.1).realize (p₂.entry.image _ w.answer.effect) rb)
  refine ⟨_,u,v,rx.full,ry.full,eq.symm ▸ o₁,eq'.symm ▸ o₂,?_⟩
  simpa only [nativeEvents,List.length_map] using len

theorem Setup.finite_pair (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) (pub : Same l a b) (env : CoreScope l msg base top sc ctx) (fit : l.fits) (more : l.table.indices ≠ []) {x y : Snapshot} (la : x.live sc) (lb : y.live sc) {m : Nat}
    (z : Screened l msg base a keys n (traversed l (memory a)) point x.cpu) (w : Screened l msg base b keys m (traversed l (memory b)) point y.cpu)
    (ok : accumulated l (memory a) = some point) (ok' : accumulated l (memory b) = some point)
    (finite : point.isInfinity = false) :
    ∃ e u v, Full left x e u ∧ Full right y e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ BlsCoreVerifyPoint.RISCV64.Stages.instructionBound (g fit) + 23 := by
  have h := p.loop fit more
  have r := p₂.loop fit more
  obtain ⟨e,len,ra,rb,ca,cb⟩ := z.core_pair h.toCompareAccess finite r.toCompareAccess w
  obtain ⟨log,u,v,nlog,xa,xb,oa,ob⟩ := p.core_pair p₂ pub fit ca cb
  have za := ca.completed p.entry.inputs fit ok finite oa
  have zb := cb.completed p₂.entry.inputs fit ok' finite ob
  obtain ⟨i,ri,eqi⟩ := h.toLoopSite.realize left la z.data.effect ra
  obtain ⟨j,rj,eqj⟩ := r.toLoopSite.realize right lb w.data.effect rb
  obtain ⟨m₁,t₁,eq₁⟩ := p.run_core (left := left) env fit ca ri.live eqi xa
  obtain ⟨m₂,t₂,eq₂⟩ := p₂.run_core (left := right) env fit cb rj.live eqj xb
  subst u
  subst v
  obtain ⟨k,f,g',s₁,s₂,r₁,r₂,nk⟩ := p.leave (left := left) (right := right) p₂ pub t₁.live t₂.live za zb
  refine ⟨_,_,_,(ri.full.append t₁).append s₁,(rj.full.append t₂).append s₂,r₁,r₂,?_⟩
  simp only [List.length_append,nativeEvents,List.length_map,len]
  omega

#print axioms Setup.leave
#print axioms Setup.finite_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
