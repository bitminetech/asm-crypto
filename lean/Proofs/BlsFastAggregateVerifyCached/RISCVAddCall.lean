import Proofs.BlsFastAggregateVerifyCached.RISCVPush
import Proofs.BlsFastAggregateVerifyCached.RISCVHitPair
import Proofs.BlsFastAggregateVerifyCached.Operand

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
variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Uncompress (encodePoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointValue coordinates)

structure Adding (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p q : G1 Fp) (s t : CPU) : Prop where
  entry : Entered .add base s t
  resident : Resident l msg a (n+1) left s
  childStack : t.reg 2#5 = (stack a).child
  first : t.reg 10#5 = (stack a).body
  second : t.reg 11#5 = (l.table.slot i).base + 56#64
  output : t.reg 12#5 = (temporary (stack a)).base
  acc : pointValue (memory t) (t.reg 10#5) = coordinates p
  xbytes : (readWords (memory t) (t.reg 11#5)).bytes = (encodePoint q).x
  ybytes : (readWords (memory t) (t.reg 11#5 + 48#64)).bytes = (encodePoint q).y
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base a) (ok : i < l.table.count) {q : G1 Fp}
  (z : Resolved l msg base a n i (i::tail).length keys c point t)
  (accepted : G1.keyValidatePoint (keys i) = .ok q) (valid : ValidCache l.table.count c)

include z accepted in
theorem Resolved.add_site : t.pc = base+BitVec.ofNat 64 CallSite.add.start := by
  rw [z.pos,keyRejected,accepted]
  rfl

include z h ok accepted valid in
theorem Resolved.adding :
    Adding l msg base a n i (i::tail).length keys c point q t (calling base .add t) := by
  have e : Entered .add base t (calling base .add t) :=
    entered_effect .add base t
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  have keep := frame.preserve v z.data
  have acc : (calling base .add t).reg 10#5 = (stack a).body := e.first.trans z.resident.sp
  have aff : (calling base .add t).reg 11#5 = (l.table.slot i).base + 56#64 := by
    rw [e.second,CallSite.second,z.entry]
  have bytes := keep.table.affine valid ok accepted
  refine ⟨e,z.resident,call_stack e z.resident.sp,acc,aff,?_,?_,?_,?_,keep,frame.localFrame v.room⟩
  · rw [e.third,CallSite.third,z.resident.sp]
    rfl
  · rw [acc]
    exact keep.acc
  · rw [aff]
    exact bytes.1
  · rw [aff,BitVec.add_assoc]
    exact bytes.2

include z h ok accepted valid in
theorem Resolved.add_pair {y : CPU} (r : CallAccess l msg dst base b)
    (other : Resolved l msg base b n i (i::tail).length keys d point y)
    (good : ValidCache l.table.count d) :
    ∃ e, List.length e = 4 ∧
      Replay base t e (calling base .add t) ∧ Replay base y e (calling base .add y) ∧
      Adding l msg base a n i (i::tail).length keys c point q t (calling base .add t) ∧
      Adding l msg base b n i (i::tail).length keys d point q y (calling base .add y) := by
  obtain ⟨e,len,v,w⟩ := h.pair r .add z.data.effect other.data.effect
    (z.add_site accepted) (other.add_site accepted)
  exact ⟨e,len,v,w,z.adding h ok accepted valid,other.adding r ok accepted good⟩

#print axioms Resolved.add_site
#print axioms Resolved.adding
#print axioms Resolved.add_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
