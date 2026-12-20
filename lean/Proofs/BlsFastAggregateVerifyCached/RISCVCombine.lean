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

include h r left right same live otherLive valid good curve accepted in
theorem Resolved.combine
    (hi : l.table.reads i) (progress : l.table.indices.drop n = i::tail)
    (length : n + (i::tail).length = l.table.indices.length)
    (lhs : Resolved l msg base a n i (i::tail).length keys c point p.cpu)
    (rhs : Resolved l msg base b n i (i::tail).length keys d point u.cpu) :
    ∃ e x y, List.length e ≤ BlsG1AddAffine.RISCV64.traceBound + 100 ∧
      Segment left p e x ∧ Segment right u e y ∧
      Following l msg base a keys (n+1) tail (G1.add point q) (updated keys c i) x.cpu ∧
      Following l msg base b keys (n+1) tail (G1.add point q) (updated keys d i) y.cpu := by
  obtain ⟨args,na,call,call',start,start'⟩ :=
    lhs.add_pair h.toCompareAccess hi.2 accepted valid r.toCompareAccess rhs good
  obtain ⟨a',pa,eq⟩ := h.realize left live lhs.data.effect call
  obtain ⟨b',pb,eq'⟩ := r.realize right otherLive rhs.data.effect call'
  rw [← eq] at start
  rw [← eq'] at start'
  obtain ⟨run,m,m',xk,yk,xa,ya,nu,v,v',found,found'⟩ :=
    Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages.add_pair h.entry.inputs hi curve accepted start right r.entry.inputs start' pa.live pb.live
      (h.addition hi start pa.live.agree) (r.addition hi start' pb.live.agree)
      h.aligned same left a'.tick b'.tick
  have sa := Segment.child (p := a') v
  have sb := Segment.child (p := b') v'
  obtain ⟨move,nm,mp,mp',moved,moved'⟩ :=
    found.move_pair h.toShiftAccess h.entry.inputs r.toShiftAccess r.entry.inputs found' same
  have next : n+1+tail.length = l.table.indices.length := by
    rw [List.length_cons] at length
    omega
  obtain ⟨k,nk,p,p',out,out'⟩ := moved.pair h.toShiftAccess (Table.drop_next progress)
    next r.toShiftAccess moved'
  obtain ⟨final,j,ex⟩ := h.realize left sa.live found.data.effect (mp.append p)
  obtain ⟨final',j',ey⟩ := r.realize right sb.live found'.data.effect (mp'.append p')
  rw [← ex] at out
  rw [← ey] at out'
  refine ⟨_,_,_,?_,(pa.append sa).append j,(pb.append sb).append j',out,out'⟩
  simp only [List.length_append]
  omega

#print axioms Resolved.combine

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
