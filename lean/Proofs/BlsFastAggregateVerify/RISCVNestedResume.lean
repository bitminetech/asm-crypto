import Proofs.BlsFastVerify.RISCVComplete
import Proofs.BlsFastAggregateVerify.RISCVNestedWorker
import Proofs.BlsFastAggregateVerify.RISCVNestedSum

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsCoreVerify (wire)
open Crypto.BlsXmd.RISCV64 (Context Plain)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
variable {top : Addr} {c : Context} {g : Grant l.hash c top}

variable {origin origin₁ : CPU}

theorem Setup.nested_resume_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (initial : AccessReady base sc a) (initial' : AccessReady base sc b)
    (first : NestedVisit ctx m origin a log n s x) (second : NestedVisit other m' origin₁ b log n' t x')
    (h : SumDone l msg base a s) (j : SumDone l msg base b t) :
    ∃ k ma mb sa sb ya yb, List.length k ≤ log.length + resumeLimit g a ∧
      NestedVisit ctx m origin a k ma sa ya ∧ NestedVisit other m' origin₁ b k mb sb yb ∧
      Finished l msg base a sa ∧ Finished l msg base b sb := by
  obtain ⟨e,nf,r,z,eq,la,lb⟩ := h.decisions j p.entry q.entry pub.keys
  obtain ⟨_,_,va⟩ := first.walk p.entry initial (h.toProgress.effect p.entry) r (routed_fixed base _)
  obtain ⟨_,_,vb⟩ := second.walk q.entry initial' (j.toProgress.effect q.entry) z (routed_fixed base _)
  have ca := la.result
  have cb := lb.result
  by_cases ok : s.reg 10#5 = 0
  · have ok' := eq.symm.trans ok
    rw [if_pos ok] at ca
    rw [if_pos ok'] at cb
    obtain ⟨f,k,i,i'⟩ := p.entry.invoke_pair q.entry (site := .compress) ca.toProgress cb.toProgress pub.sp
    obtain ⟨_,_,wa⟩ := va.walk p.entry initial (ca.toProgress.effect p.entry) i (dispatch_fixed .compress base _)
    obtain ⟨_,_,wb⟩ := vb.walk q.entry initial' (cb.toProgress.effect q.entry) i' (dispatch_fixed .compress base _)
    have a1 := la.encode h p.entry ok
    have b1 := lb.encode j q.entry ok'
    obtain ⟨ev,_,_,_,_,_,_,limit,rx,ry,cx,cy,fx,fy⟩ := a1.run_pair b1 p.entry q.entry
      (p.encode a1.sent.landed (a1.sent.effect p.entry))
      (q.encode b1.sent.landed (b1.sent.effect q.entry)) pub.stack_eq ctx other
      (log ++ nativeEvents e ++ nativeEvents f).length wa.path.live wb.path.live
    obtain ⟨g₁,ma,mb,sa,sb,ya,yb,bound,ex,ey,ox,oy⟩ := p.nested_core_pair q pub inc left right initial initial'
      (wa.follow rx fx) (wb.follow ry fy) cx cy
    refine ⟨g₁,ma,mb,sa,sb,ya,yb,?_,ex,ey,ox,oy⟩
    simp only [List.length_append,nativeEvents,List.length_map] at bound
    unfold resumeLimit
    omega
  · have bad : t.reg 10#5 ≠ 0 := fun x => ok (eq.trans x)
    rw [if_neg ok] at ca
    rw [if_neg bad] at cb
    refine ⟨_,_,_,_,_,_,_,?_,va,vb,ca,cb⟩
    rw [List.length_append,nativeEvents,List.length_map]
    unfold resumeLimit
    omega

#print axioms Setup.nested_resume_pair

end Crypto.BlsFastVerify.RISCV64.Stages
