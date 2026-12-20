import Proofs.BlsFastAggregateVerifyCached.RISCVAfterLoop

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


theorem Setup.nonempty (p : Setup l msg dst base sc g a) (p₂ : Setup l msg dst base sc g b) (pub : Same l a b) (env : CoreScope l msg base top sc ctx) (fit : l.fits) (more : l.table.indices ≠ []) {ma mb : Machine}
    (la : (initialSnapshot ma a).live sc) (lb : (initialSnapshot mb b).live sc) :
    ∃ e u v, Full left (initialSnapshot ma a) e u ∧ Full right (initialSnapshot mb b) e v ∧
      Outcome l a u.cpu ∧ Outcome l b v.cpu ∧ List.length e ≤ loopBound l + (BlsCoreVerifyPoint.RISCV64.Stages.instructionBound (g fit) + 57) := by
  have h := p.loop fit more
  have r := p₂.loop fit more
  obtain ⟨e,x,y,ra,rb,k,za,zb⟩ := h.toLoopSite.visit_pair r.toLoopSite left right pub.sp fit more
    la lb h.table (r.table.change_keys pub.key) (p.valid fit more) (p₂.valid fit more) pub.hits
  rw [pub.key.aggregate_eq,pub.key.visit_eq] at zb
  obtain ⟨f,u,v,qa,qb,oa,ob,nf⟩ := p.after_loop (left := left) (right := right) p₂ pub env fit more ra.live rb.live za zb
  refine ⟨_,_,_,ra.full.append qa,rb.full.append qb,oa,ob,?_⟩
  rw [List.length_append,nativeEvents,List.length_map]
  exact Nat.add_le_add k nf

#print axioms Setup.nonempty

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
