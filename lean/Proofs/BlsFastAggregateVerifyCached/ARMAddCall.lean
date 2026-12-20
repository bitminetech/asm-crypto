import Proofs.BlsFastAggregateVerifyCached.ARMPush
import Proofs.BlsFastAggregateVerifyCached.ARMHitPair
import Proofs.BlsFastAggregateVerifyCached.Operand

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Wrapper (hinted)
variable {fast : Bool}

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Crypto.BlsG1Uncompress (encodePoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointValue coordinates)

structure Adding (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p q : G1 Fp) (s t : State) : Prop where
  entry : Entered .add base s t
  resident : Resident l msg fast a (n+1) left s
  childStack : t.sp = (stack a).child
  first : t.readReg64 .x0 = (stack a).body
  second : t.readReg64 .x1 = (l.table.slot i).base + 56#64
  output : t.readReg64 .x2 = (temporary (stack a)).base
  acc : pointValue (memory t) (t.readReg64 .x0) = coordinates p
  xbytes : (readWords (memory t) (t.readReg64 .x1)).bytes = (encodePoint q).x
  ybytes : (readWords (memory t) (t.readReg64 .x1 + 48#64)).bytes = (encodePoint q).y
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base a) (ok : i < l.table.count) {q : G1 Fp}
  (z : Resolved l msg base fast a n i (i::tail).length keys c point t)
  (accepted : G1.keyValidatePoint (keys i) = .ok q) (valid : ValidCache l.table.count c)

include z accepted in
theorem Resolved.add_site : t.pc = base+BitVec.ofNat 64 CallSite.add.start := by
  rw [z.pos,keyRejected,accepted]
  rfl

include z h ok accepted valid in
theorem Resolved.adding :
    Adding l msg base fast a n i (i::tail).length keys c point q t (calling base .add t) := by
  have e : Entered .add base t (calling base .add t) :=
    entered_effect .add base t (z.add_site accepted)
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  have keep := frame.preserve v z.data
  have acc : (calling base .add t).readReg64 .x0 = (stack a).body := e.first.trans z.resident.sp
  have aff : (calling base .add t).readReg64 .x1 = (l.table.slot i).base + 56#64 := by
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
theorem Resolved.add_pair {y : State} (r : CallAccess l msg dst base b)
    (other : Resolved l msg base fast b n i (i::tail).length keys d point y)
    (good : ValidCache l.table.count d) (same : a.sp = b.sp) :
    ∃ e, List.length e = 4 ∧
      LinkedExecution (imageAt base) t e (calling base .add t) ∧ LinkedExecution (imageAt base) y e (calling base .add y) ∧
      Adding l msg base fast a n i (i::tail).length keys c point q t (calling base .add t) ∧
      Adding l msg base fast b n i (i::tail).length keys d point q y (calling base .add y) := by
  obtain ⟨e,len,v,w⟩ := h.pair r .add z.data.effect other.data.effect
    (z.add_site accepted) (other.add_site accepted)
    z.resident.live other.resident.live z.resident.sp other.resident.sp same
  exact ⟨e,len,v,w,z.adding h ok accepted valid,other.adding r ok accepted good⟩

#print axioms Resolved.add_site
#print axioms Resolved.adding
#print axioms Resolved.add_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
