import Proofs.BlsG1Uncompress.RISCVWire
import Proofs.BlsG1Uncompress.ARMBytes
import Proofs.BlsFastAggregateVerifyCached.RISCVPush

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
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)

structure Validating (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (s t : CPU) : Prop where
  entry : Entered .validate base s t
  resident : Resident l msg a (n+1) left s
  cache : s.reg 26#5 = (l.table.slot i).base
  key : s.reg 25#5 = (l.table.input i).base
  childStack : t.reg 2#5 = (stack a).child
  input : t.reg 10#5 = (l.table.input i).base
  output : t.reg 11#5 = (temporary (stack a)).base
  bytes : callerBytes t = keys i
  data : SumState l (stack a) (memory a) keys c p (memory t)
  saved : Unchanged (memory s) (memory t) (stack a).localFrame

variable (h : CallAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base a n i (i::tail).length keys c s t) (cold : ¬(c i).hit (keys i))

include z cold in
theorem AtProbe.miss_site : t.pc = base+BitVec.ofNat 64 CallSite.validate.start := by
  rw [z.pos,if_neg cold]
  rfl

include z h g ok in
theorem AtProbe.validating :
    Validating l msg base a n i (i::tail).length keys c point t (calling base .validate t) := by
  have e : Entered .validate base t (calling base .validate t) :=
    entered_effect .validate base t
  have d := g.data
  rw [← z.mem] at d
  have v := h.entry.inputs
  have frame := call_frame v e z.resident.sp
  have keep := frame.preserve v d
  have key : (calling base .validate t).reg 10#5 = (l.table.input i).base := e.first.trans z.input
  refine ⟨e,z.resident,z.entry,z.input,call_stack e z.resident.sp,key,?_,?_,keep,frame.localFrame v.room⟩
  · rw [e.second,CallSite.second,z.resident.sp]
    rfl
  · rw [callerBytes,key,← read_word_bytes]
    exact keep.table.key i ⟨Table.member_of_drop g.progress,ok⟩

include z h g ok cold in
theorem AtProbe.miss_pair {x y : CPU} (q : CallAccess l msg dst base b)
    (u : LoopTop l msg base b keys n (i::tail) point d x) (other : AtProbe l msg base b n i (i::tail).length keys d x y)
    (miss : ¬(d i).hit (keys i)) :
    ∃ e, List.length e = 3 ∧
      Replay base t e (calling base .validate t) ∧ Replay base y e (calling base .validate y) ∧
      Validating l msg base a n i (i::tail).length keys c point t (calling base .validate t) ∧
      Validating l msg base b n i (i::tail).length keys d point y (calling base .validate y) := by
  have p := g.data.effect
  have r := u.data.effect
  rw [← z.mem] at p
  rw [← other.mem] at r
  obtain ⟨e,len,v,w⟩ := h.pair q .validate p r (z.miss_site cold) (other.miss_site miss)
  exact ⟨e,len,v,w,z.validating h g ok,other.validating q u ok⟩

#print axioms AtProbe.miss_site
#print axioms AtProbe.validating
#print axioms AtProbe.miss_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
