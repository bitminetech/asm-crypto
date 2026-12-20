import Proofs.BlsFastAggregateVerifyCached.ARMTagPath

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

variable (h : ProbeAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)

include h g ok in
theorem LoopTop.tag_pair (q : ProbeAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d t) (same : a.sp = b.sp)
    (empty : (c i).status = 0#64 ↔ (d i).status = 0#64) :
    ∃ s' t' e, List.length e ≤ 29 ∧
      LinkedExecution (imageAt base) s e s' ∧ LinkedExecution (imageAt base) t e t' ∧
      AtTag l msg base fast a n i (i::tail).length c s s' ∧
      AtTag l msg base fast b n i (i::tail).length d t t' := by
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.slot_pair h.toLocateAccess ok q.toLocateAccess u same
  have eq : (statusEvents s') = (statusEvents t') := by
    have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
    simp only [statusEvents,lhs.pos,rhs.pos,lhs.resident.sp,rhs.resident.sp,stackEq,
      lhs.entry,rhs.entry,lhs.tag_pc g ok,rhs.tag_pc u ok,empty]

  refine ⟨_,_,_,?_,v.append (lhs.path h g ok),w.append ?_,lhs.result g ok,rhs.result u ok⟩
  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 2)
  · rw [eq]
    exact rhs.path q u ok

variable (y : AtTag l msg base fast a n i (i::tail).length c s t)

include g y ok in
theorem AtTag.hit_iff (nonempty : (c i).status ≠ 0#64) :
    (BlsKeyCacheFill.compareAt (memory t) (t.readReg64 .x28) (t.readReg64 .x27) = 0#64) ↔
    (c i).hit (keys i) := by
  have tagEq : (memory s).read64 (l.table.slot i).base = (c i).status :=
    congrArg BlsKeyCacheFill.Entry.status (g.data.table.slot _ ok)
  rw [y.entry,y.input,y.mem,g.data.table.hit ⟨Table.member_of_drop g.progress,ok⟩,
    tagEq,and_iff_right nonempty]

#print axioms LoopTop.tag_pair
#print axioms AtTag.hit_iff

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
