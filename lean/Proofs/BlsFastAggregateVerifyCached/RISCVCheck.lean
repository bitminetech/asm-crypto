import Proofs.BlsFastAggregateVerifyCached.RISCVTagPair
import Proofs.BlsFastAggregateVerifyCached.RISCVCompareEvents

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

structure CompareAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop extends ProbeAccess l msg dst base a where
  keyWords : ∀ i, l.table.reads i → Read a ((l.table.input i).base) 6
  slotWords : ∀ i, l.table.reads i → Read a ((l.table.slot i).base + 8#64) 6

structure AtProbe (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : CPU) (n i left : Nat) (keys : KeyTable) (c : Cache) (s t : CPU) : Prop where
  pos : t.pc = if (c i).hit (keys i) then base+254#64 else base+266#64
  resident : Resident l msg a (n+1) left t
  input : t.reg 25#5 = (l.table.input i).base
  entry : t.reg 26#5 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s)
  (ok : i < l.table.count) (z : AtTag l msg base a n i (i::tail).length c s t) (nonempty : (c i).status ≠ 0#64)

include z nonempty in
theorem AtTag.position : t.pc = base+214#64 := by rw [z.pos,if_neg nonempty]

include z in
theorem AtTag.empty (isEmpty : (c i).status = 0#64) :
    AtProbe l msg base a n i (i::tail).length keys c s t := by
  refine ⟨?_,z.resident,z.input,z.entry,z.mem⟩
  rw [z.pos,if_pos isEmpty,if_neg (fun h => h.1 isEmpty)]

include z h g ok in
theorem AtTag.grants : Read t (t.reg 26#5 + 8#64) 6 ∧ Read t (t.reg 25#5) 6 := by
  have active : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  have keep := g.data.effect.access
  rw [← z.mem] at keep
  rw [z.entry,z.input]
  constructor <;> intro j hj
  · exact retained_access keep _ (h.slotWords i active j hj)
  · exact retained_access keep _ (h.keyWords i active j hj)

include z g ok nonempty in
theorem AtTag.compare_pc :
    (checkedKey t).pc = if (c i).hit (keys i) then base+254#64 else base+266#64 := by
  rw [checked_pc]
  have e := z.hit_iff g ok nonempty
  unfold memory at e
  simp only [e,z.position nonempty,BitVec.add_assoc]
  split <;> rfl

include z h g ok nonempty in
theorem AtTag.checked_path : Replay base t (compareTrace t) (checkedKey t) := by
  have effect := g.data.effect
  rw [← z.mem] at effect
  obtain ⟨left,right⟩ := z.grants h g ok
  exact compare_path t (h.entry.image t effect) (h.entry.code t effect)
    (z.position nonempty) left right

#print axioms AtTag.position
#print axioms AtTag.empty
#print axioms AtTag.grants
#print axioms AtTag.compare_pc
#print axioms AtTag.checked_path

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
