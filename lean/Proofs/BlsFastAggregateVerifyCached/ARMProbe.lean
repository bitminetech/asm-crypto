import Proofs.BlsFastAggregateVerifyCached.ARMCheck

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

attribute [local irreducible] comparison

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s)
  (ok : i < l.table.count) (z : AtTag l msg base fast a n i (i::tail).length c s t) (nonempty : (c i).status ≠ 0#64)

include g z ok nonempty h in
theorem AtTag.checked : AtProbe l msg base fast a n i (i::tail).length keys c s (checkedKey t) := by
  have r := z.resident
  obtain ⟨left,right⟩ := z.grants h g ok
  have p := compare_all t left right
  refine ⟨z.compare_pc h g ok nonempty,?_,?_,?_,?_⟩
  all_goals rw [checked_end,compare_end]
  all_goals generalize runDecoded comparison t = state at p ⊢
  · refine ⟨⟨p.keys.trans r.regs.key,p.index.trans r.regs.cursor,p.bound.trans r.regs.cache,
      p.cache.trans r.regs.message,p.signature.trans r.regs.signature,p.work.trans r.regs.work,
      p.output.trans r.regs.output,p.remaining.trans r.regs.remaining⟩,
      p.stack.trans r.sp,?_,p.live.trans r.live,r.fixed.trans ?_⟩
    · change Unchanged _ state.mem _
      rw [p.memory]
      exact r.saved
    · exact ⟨p.platform,BlsXmd.ARM64.vector_registers p.vectors,fun _ => p.vectors,p.fpsr,p.tp⟩
  · exact p.key.trans z.input
  · exact p.entry.trans z.entry
  · exact p.memory.trans z.mem

include h g ok in
theorem LoopTop.probe_pair (q : CompareAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d t) (same : a.sp = b.sp)
    (sameHits : SameHits keys l.table.count (i::tail) c d) :
    ∃ s' t' e, List.length e ≤ 52 ∧
      LinkedExecution (imageAt base) s e s' ∧ LinkedExecution (imageAt base) t e t' ∧
      AtProbe l msg base fast a n i (i::tail).length keys c s s' ∧
      AtProbe l msg base fast b n i (i::tail).length keys d t t' := by
  obtain ⟨empty,matchKey⟩ := sameHits i List.mem_cons_self ok
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.tag_pair h.toProbeAccess ok q.toProbeAccess u same empty
  by_cases vacant : (c i).status = 0#64
  · exact ⟨s',t',e,by omega,v,w,lhs.empty vacant,rhs.empty (empty.mp vacant)⟩
  have used := mt empty.mpr vacant
  have eq : (compareEvents s'.pc s'.sp (s'.readReg64 .x28) (s'.readReg64 .x27) (checkedKey s').pc) = (compareEvents t'.pc t'.sp (t'.readReg64 .x28) (t'.readReg64 .x27) (checkedKey t').pc) := by
    have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
    simp only [lhs.position vacant,rhs.position used,lhs.entry,rhs.entry,lhs.input,rhs.input,
      lhs.resident.sp,rhs.resident.sp,stackEq,lhs.compare_pc h g ok vacant,
      rhs.compare_pc q u ok used,matchKey]
  refine ⟨_,_,_,?_,v.append (lhs.checked_path h g ok vacant),w.append ?_,
    lhs.checked h g ok vacant,rhs.checked q u ok used⟩
  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 23)
  · rw [eq]
    exact rhs.checked_path q u ok used

#print axioms AtTag.checked
#print axioms LoopTop.probe_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
