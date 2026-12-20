import Proofs.BlsFastAggregateVerifyCached.ARMTagPair
import Proofs.BlsFastAggregateVerifyCached.ARMComparePath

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

structure CompareAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop extends ProbeAccess l msg dst base a where
  keyWords : ∀ i, l.table.reads i → HasKey a.mem ((l.table.input i).base)
  slotWords : ∀ i, l.table.reads i → HasKey a.mem ((l.table.slot i).base + 8#64)

structure AtProbe (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (keys : KeyTable) (c : Cache) (s t : State) : Prop where
  pos : t.pc = if (c i).hit (keys i) then base+392#64 else base+408#64
  resident : Resident l msg fast a (n+1) left t
  input : t.readReg64 .x27 = (l.table.input i).base
  entry : t.readReg64 .x28 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : CompareAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s)
  (ok : i < l.table.count) (z : AtTag l msg base fast a n i (i::tail).length c s t) (nonempty : (c i).status ≠ 0#64)

include z nonempty in
theorem AtTag.position : t.pc = base+300#64 := by rw [z.pos,if_neg nonempty]

include z in
theorem AtTag.empty (isEmpty : (c i).status = 0#64) :
    AtProbe l msg base fast a n i (i::tail).length keys c s t := by
  refine ⟨?_,z.resident,z.input,z.entry,z.mem⟩
  rw [z.pos,if_pos isEmpty,if_neg (fun h => h.1 isEmpty)]

include z h g ok in
theorem AtTag.grants : HasKey t.mem (t.readReg64 .x28+8#64) ∧ HasKey t.mem (t.readReg64 .x27) := by
  have active : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  have keep := g.data.effect.access
  rw [← z.mem] at keep
  rw [z.entry,z.input]
  constructor <;> intro j hj
  · exact keep.reads _ _ (h.slotWords i active j hj)
  · exact keep.reads _ _ (h.keyWords i active j hj)

include z g ok nonempty h in
theorem AtTag.compare_pc :
    (checkedKey t).pc = if (c i).hit (keys i) then base+392#64 else base+408#64 := by
  obtain ⟨left,right⟩ := z.grants h g ok
  rw [checked_pc _ left right]
  have e := z.hit_iff g ok nonempty
  unfold memory at e
  simp only [e,z.position nonempty,BitVec.add_assoc]
  split <;> rfl

include z h g ok nonempty in
theorem AtTag.checked_path : LinkedExecution (imageAt base) t (compareEvents t.pc t.sp (t.readReg64 .x28) (t.readReg64 .x27) (checkedKey t).pc) (checkedKey t) := by
  have effect := g.data.effect
  rw [← z.mem] at effect
  obtain ⟨left,right⟩ := z.grants h g ok
  exact compare_linked t (z.position nonempty) z.resident.live (h.entry.image t effect) left right

#print axioms AtTag.position
#print axioms AtTag.empty
#print axioms AtTag.grants
#print axioms AtTag.compare_pc
#print axioms AtTag.checked_path

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
