import Proofs.BlsFastAggregateVerifyCached.X86Check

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

variable (h : CompareAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s)
  (ok : i < l.table.count) (z : AtTag l msg base a n i (i::tail).length c s t) (nonempty : (c i).status ≠ 0#64)

include g z ok nonempty in
theorem AtTag.checked : AtProbe l msg base a n i (i::tail).length keys c s (checkedKey t) := by
  have r := z.resident
  have p := compare_all t r.live
  have mem : memory (checkedKey t) = memory t := by
    change byteView (execute comparison t).mem = _
    rw [p.memory]
    rfl
  refine ⟨z.compare_pc g ok nonempty,?_,?_,?_,?_⟩
  · refine ⟨⟨p.keys.trans r.regs.key,p.index.trans r.regs.cursor,p.cache.trans r.regs.cache,
      p.stop.trans r.regs.work⟩,p.stack.trans r.sp,?_,p.live,?_,p.df.trans r.direction⟩
    · rw [mem];exact r.saved
    · rw [mem];exact r.spills
  · exact p.key.trans z.input
  · exact p.entry.trans z.entry
  · exact mem.trans z.mem

include h g ok in
theorem LoopTop.probe_pair (q : CompareAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d t) (same : a.regs.get .rsp = b.regs.get .rsp)
    (sameHits : SameHits keys l.table.count (i::tail) c d) :
    ∃ s' t' e, List.length e ≤ 64 ∧
      Traverse fast base auth s e s' ∧ Traverse fast base right t e t' ∧
      AtProbe l msg base a n i (i::tail).length keys c s s' ∧
      AtProbe l msg base b n i (i::tail).length keys d t t' := by
  obtain ⟨empty,_⟩ := sameHits i List.mem_cons_self ok
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.tag_pair h.toProbeAccess ok q.toProbeAccess u same
  by_cases vacant : (c i).status = 0#64
  · exact ⟨s',t',e,by omega,v,w,lhs.empty vacant,rhs.empty (empty.mp vacant)⟩
  have used := mt empty.mpr vacant
  have eq : (record s'.rip compareKey (Wrapper.comparisonRows s')) = (record t'.rip compareKey (Wrapper.comparisonRows t')) := by
    rw [Wrapper.comparisonRows,Wrapper.comparisonRows,lhs.position vacant,rhs.position used,
      lhs.input,rhs.input,lhs.entry,rhs.entry]
  refine ⟨_,_,_,?_,v.append (lhs.checked_path h g ok vacant),w.append ?_,
    lhs.checked g ok vacant,rhs.checked u ok used⟩
  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 35)
  · rw [eq]
    exact rhs.checked_path q u ok used

#print axioms AtTag.checked
#print axioms LoopTop.probe_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
