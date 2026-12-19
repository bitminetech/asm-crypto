import Proofs.BlsFastVerify.RISCVComplete
import Proofs.BlsFastAggregateVerify.RISCVNestedVisit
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

theorem Setup.nested_core_pair (p : Setup l msg dst base sc g a) (q : Setup l msg dst base sc g b)
    (pub : Same l a b) (inc : Included c.sc sc)
    (left : Platform l msg base top sc a) (right : Platform l msg base top sc b)
    (initial : AccessReady base sc a) (initial' : AccessReady base sc b)
    (first : NestedVisit ctx m origin a log n s x) (second : NestedVisit other m' origin₁ b log n' t x')
    (ca : AtCore l msg base a s) (cb : AtCore l msg base b t) :
    ∃ k ma mb sa sb ya yb, List.length k ≤ log.length + BlsCoreVerify.RISCV64.Stages.instructionBound (l := l.core (stack a)) g + 7 ∧
      NestedVisit ctx m origin a k ma sa ya ∧ NestedVisit other m' origin₁ b k mb sb yb ∧
      Finished l msg base a sa ∧ Finished l msg base b sb := by
  obtain ⟨e,nf,r,z⟩ := p.entry.invoke_pair q.entry (site := .core) ca.toProgress cb.toProgress pub.sp
  obtain ⟨_,_,va⟩ := first.walk p.entry initial (ca.toProgress.effect p.entry) r (dispatch_fixed .core base _)
  obtain ⟨_,_,vb⟩ := second.walk q.entry initial' (cb.toProgress.effect q.entry) z (dispatch_fixed .core base _)
  have h := ca.send p.entry
  have j := cb.send q.entry
  have ea := h.effect p.entry
  have eb := j.effect q.entry
  have la := h.landed.worker_setup p.entry ea p.aligned (p.worker h.landed ea)
  have lb := j.landed.worker_setup q.entry eb q.aligned (q.worker j.landed eb)
  have same := h.worker_same j p.entry q.entry ca cb pub.stack_eq pub.keys pub.sig
  have rightSite := right j.landed eb
  rw [← pub.stack_eq] at lb rightSite
  obtain ⟨k,u,v,ma,mb,ya,yb,limit,i,i',ox,oy⟩ := la.continue_pair lb same inc
    (left h.landed ea) rightSite (p.loaded h.landed ea) (q.loaded j.landed eb) ctx other va.path vb.path
  rw [pub.stack_eq] at oy
  refine ⟨k,ma,mb,u,v,ya,yb,?_,
    ⟨⟨i.run,i.live,i.system,i.rights⟩,va.fixed.trans i.fixed⟩,
    ⟨⟨i'.run,i'.live,i'.system,i'.rights⟩,vb.fixed.trans i'.fixed⟩,
    h.finished p.entry ca ox,j.finished q.entry cb oy⟩
  rw [List.length_append,nativeEvents,List.length_map] at limit
  omega

#print axioms Setup.nested_core_pair

end Crypto.BlsFastVerify.RISCV64.Stages
