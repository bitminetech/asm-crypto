import Proofs.BlsFastAggregateVerifyCached.RISCVTagPath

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

variable (h : ProbeAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)

include h g ok in
theorem LoopTop.tag_pair (q : ProbeAccess l msg dst base b)
    (u : LoopTop l msg base b keys n (i::tail) point d t)
     :
    ∃ s' t' e, List.length e ≤ 14 ∧
      Replay base s e s' ∧ Replay base t e t' ∧
      AtTag l msg base a n i (i::tail).length c s s' ∧
      AtTag l msg base b n i (i::tail).length d t t' := by
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.slot_pair h.toLocateAccess ok q.toLocateAccess u
  have eq : (statusLog s') = (statusLog t') := by
    have eq26 : s'.reg 26 = t'.reg 26 := lhs.entry.trans rhs.entry.symm
    rw [statusLog,statusLog,lhs.pos,rhs.pos,eq26]

  refine ⟨_,_,_,?_,v.append (lhs.path h g ok),w.append ?_,lhs.result g ok,rhs.result u ok⟩
  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 2)
  · rw [eq]
    exact rhs.path q u ok

variable (y : AtTag l msg base a n i (i::tail).length c s t)

include g y ok in
theorem AtTag.hit_iff (nonempty : (c i).status ≠ 0#64) :
    (BlsKeyCacheFill.compareAt (memory t) (t.reg 26#5) (t.reg 25#5) = 0#64) ↔
    (c i).hit (keys i) := by
  have tagEq : (memory s).read64 (l.table.slot i).base = (c i).status :=
    congrArg BlsKeyCacheFill.Entry.status (g.data.table.slot _ ok)
  rw [y.entry,y.input,y.mem,g.data.table.hit ⟨Table.member_of_drop g.progress,ok⟩,
    tagEq,and_iff_right nonempty]

#print axioms LoopTop.tag_pair
#print axioms AtTag.hit_iff

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
