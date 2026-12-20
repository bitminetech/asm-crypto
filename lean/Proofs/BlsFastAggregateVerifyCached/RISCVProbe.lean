import Proofs.BlsFastAggregateVerifyCached.RISCVCheck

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

attribute [local irreducible] comparison

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s)
  (ok : i < l.table.count) (z : AtTag l msg base a n i (i::tail).length c s t) (nonempty : (c i).status ≠ 0#64)

include g z ok nonempty in
theorem AtTag.checked : AtProbe l msg base a n i (i::tail).length keys c s (checkedKey t) := by
  have r := z.resident
  have p := compare_all t
  refine ⟨z.compare_pc g ok nonempty,?_,?_,?_,?_⟩
  all_goals rw [checkedKey,compare_end]
  all_goals generalize comparison t = state at p ⊢
  · refine ⟨⟨p.keys.trans r.regs.key,p.index.trans r.regs.cursor,p.cache.trans r.regs.cache,
      p.bound.trans r.regs.message,p.r21.trans r.regs.signature,p.r22.trans r.regs.work,
      p.r23.trans r.regs.output,p.r24.trans r.regs.remaining⟩,
      p.stack.trans r.sp,?_,⟨p.r3.trans r.fixed.gp,p.r4.trans r.fixed.tp⟩⟩
    · change Unchanged _ state.mem _
      rw [p.memory]
      exact r.saved
  · exact p.key.trans z.input
  · exact p.entry.trans z.entry
  · exact p.memory.trans z.mem

include h g ok in
theorem LoopTop.probe_pair (q : CompareAccess l msg dst base b)
    (u : LoopTop l msg base b keys n (i::tail) point d t)
    (sameHits : SameHits keys l.table.count (i::tail) c d) :
    ∃ s' t' e, List.length e ≤ 67 ∧
      Replay base s e s' ∧ Replay base t e t' ∧
      AtProbe l msg base a n i (i::tail).length keys c s s' ∧
      AtProbe l msg base b n i (i::tail).length keys d t t' := by
  obtain ⟨empty,_⟩ := sameHits i List.mem_cons_self ok
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.tag_pair h.toProbeAccess ok q.toProbeAccess u
  by_cases vacant : (c i).status = 0#64
  · exact ⟨s',t',e,by omega,v,w,lhs.empty vacant,rhs.empty (empty.mp vacant)⟩
  have used := mt empty.mpr vacant
  have eq : (compareTrace s') = (compareTrace t') := by
    exact compare_public ((lhs.position vacant).trans (rhs.position used).symm)
      (lhs.entry.trans rhs.entry.symm) (lhs.input.trans rhs.input.symm)
  refine ⟨_,_,_,?_,v.append (lhs.checked_path h g ok vacant),w.append ?_,
    lhs.checked g ok vacant,rhs.checked u ok used⟩
  · rw [List.length_append]
    exact Nat.add_le_add len (compare_length _ |>.le)
  · rw [eq]
    exact rhs.checked_path q u ok used

#print axioms AtTag.checked
#print axioms LoopTop.probe_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
