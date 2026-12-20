import Proofs.BlsFastAggregateVerifyCached.X86TagPath

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

variable (h : ProbeAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)

include h g ok in
theorem LoopTop.tag_pair (q : ProbeAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d t) (same : a.regs.get .rsp = b.regs.get .rsp)
     :
    ∃ s' t' e, List.length e ≤ 29 ∧
      Traverse fast base auth s e s' ∧ Traverse fast base right t e t' ∧
      AtTag l msg base a n i (i::tail).length c s s' ∧
      AtTag l msg base b n i (i::tail).length d t t' := by
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.slot_pair h.toLocateAccess ok q.toLocateAccess u same
  have eq : (record s'.rip statusGate (statusRows s')) = (record t'.rip statusGate (statusRows t')) := by
    rw [statusRows,statusRows,lhs.pos,rhs.pos,lhs.entry,rhs.entry]

  refine ⟨_,_,_,?_,v.append (lhs.path h g ok),w.append ?_,lhs.result g ok,rhs.result u ok⟩
  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 2)
  · rw [eq]
    exact rhs.path q u ok

variable (y : AtTag l msg base a n i (i::tail).length c s t)

include g y ok in
theorem AtTag.hit_iff (nonempty : (c i).status ≠ 0#64) :
    (BlsKeyCacheFill.compareAt (memory t) (t.regs.get .r15) (t.regs.get .r14) = 0#64) ↔
    (c i).hit (keys i) := by
  have tagEq : (memory s).read64 (l.table.slot i).base = (c i).status :=
    congrArg BlsKeyCacheFill.Entry.status (g.data.table.slot _ ok)
  rw [y.entry,y.input,y.mem,g.data.table.hit ⟨Table.member_of_drop g.progress,ok⟩,
    tagEq,and_iff_right nonempty]

#print axioms LoopTop.tag_pair
#print axioms AtTag.hit_iff

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
