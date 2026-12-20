import Proofs.BlsFastAggregateVerifyCached.RISCVSegment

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
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient Included Trace)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed Log Realized Scheduled ValidationImage)
open Crypto.BlsG1Double (onCurve)
variable {sc : BorrowScope} {ctx : Ambient sc}

variable {p u : Snapshot} (h : LoopSite l msg dst base sc a) (r : LoopSite l msg dst base sc b)
  (left right : Ambient sc) (same : a.reg 2#5 = b.reg 2#5)
  (live : p.live sc) (otherLive : u.live sc)
  (g : LoopTop l msg base a keys n (i::tail) point c p.cpu)
  (other : LoopTop l msg base b keys n (i::tail) point d u.cpu)
  (ok : i < l.table.count) (valid : ValidCache l.table.count c) (good : ValidCache l.table.count d)
  (hits : SameHits keys l.table.count (i::tail) c d)
  (curve : onCurve point) (accepted : G1.keyValidatePoint (keys i) = .ok q)

include h r left right same live otherLive ok valid good g other hits in
theorem LoopTop.resolve :
    ∃ e x y, List.length e ≤ BlsKeyValidatePoint.RISCV64.instructionBound + 192 ∧
      Segment left p e x ∧ Segment right u e y ∧
      Resolved l msg base a n i (i::tail).length keys c point x.cpu ∧
      Resolved l msg base b n i (i::tail).length keys d point y.cpu := by
  have hi : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  obtain ⟨x,y,e,len,head,head',lhs,rhs⟩ :=
    g.probe_pair h.toCompareAccess ok r.toCompareAccess other hits
  have matchKey := (hits i List.mem_cons_self ok).2
  by_cases warm : (c i).hit (keys i)
  · obtain ⟨x',y',k,nk,m,m',z,z'⟩ :=
      lhs.hit_pair h.toCompareAccess g ok warm valid r.toCompareAccess other rhs (matchKey.mp warm) good
    obtain ⟨a',pa,eq⟩ := h.realize left live g.data.effect (head.append m)
    obtain ⟨b',pb,eq'⟩ := r.realize right otherLive other.data.effect (head'.append m')
    rw [← eq] at z
    rw [← eq'] at z'
    exact ⟨_,_,_,by rw [List.length_append];omega,pa,pb,z,z'⟩
  have cold := mt matchKey.mpr warm
  obtain ⟨args,na,call,call',start,start'⟩ :=
    lhs.miss_pair h.toCompareAccess g ok warm r.toCompareAccess other rhs cold
  obtain ⟨a',pa,eq⟩ := h.realize left live g.data.effect (head.append call)
  obtain ⟨b',pb,eq'⟩ := r.realize right otherLive other.data.effect (head'.append call')
  rw [← eq] at start
  rw [← eq'] at start'
  obtain ⟨run,m,m',xk,yk,xa,ya,nu,v,v',found,found'⟩ :=
    start.pair h.entry.inputs hi right r.entry.inputs start' pa.live pb.live
      (h.validation hi start pa.live.agree) (r.validation hi start' pb.live.agree)
      h.aligned same left a'.tick b'.tick
  have sa := Segment.child (p := a') v
  have sb := Segment.child (p := b') v'
  obtain ⟨out,out',write,nw,w,w',z,z'⟩ :=
    found.write_pair h.toWriteAccess hi r.toWriteAccess found' warm cold same
  obtain ⟨final,j,ex⟩ := h.realize left sa.live found.data.effect w
  obtain ⟨final',j',ey⟩ := r.realize right sb.live found'.data.effect w'
  rw [← ex] at z
  rw [← ey] at z'
  refine ⟨_,_,_,?_,(pa.append sa).append j,(pb.append sb).append j',z,z'⟩
  simp only [List.length_append]
  omega

#print axioms LoopTop.resolve

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
