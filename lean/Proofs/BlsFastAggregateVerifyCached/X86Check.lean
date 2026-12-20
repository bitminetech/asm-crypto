import Proofs.BlsFastAggregateVerifyCached.X86TagPair
import Proofs.BlsFastAggregateVerifyCached.X86CompareReplay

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

structure CompareAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop extends ProbeAccess l msg dst base fast auth a where
  keyWords : ∀ i, l.table.reads i → ∀ j : Nat, j < 6 → Granted auth (rd ((l.table.input i).base + BitVec.ofNat 64 (8*j)))
  slotWords : ∀ i, l.table.reads i → ∀ j : Nat, j < 6 → Granted auth (rd ((l.table.slot i).base + 8#64 + BitVec.ofNat 64 (8*j)))

structure AtProbe (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (keys : KeyTable) (c : Cache) (s t : Cpu) : Prop where
  pos : t.rip = if (c i).hit (keys i) then base+526#64 else base+541#64
  resident : Resident l msg a (n+1) left t
  input : t.regs.get .r14 = (l.table.input i).base
  entry : t.regs.get .r15 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : CompareAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s)
  (ok : i < l.table.count) (z : AtTag l msg base a n i (i::tail).length c s t) (nonempty : (c i).status ≠ 0#64)

include z nonempty in
theorem AtTag.position : t.rip = base+410#64 := by rw [z.pos,if_neg nonempty]

include z in
theorem AtTag.empty (isEmpty : (c i).status = 0#64) :
    AtProbe l msg base a n i (i::tail).length keys c s t := by
  refine ⟨?_,z.resident,z.input,z.entry,z.mem⟩
  rw [z.pos,if_pos isEmpty,if_neg (fun h => h.1 isEmpty)]

include z h g ok in
theorem AtTag.grants : ∀ d ∈ (Wrapper.comparisonRows t).flatten, Granted auth d := by
  have active : l.table.reads i := ⟨Table.member_of_drop g.progress,ok⟩
  intro d hit
  simp [Wrapper.comparisonRows,compareRows,wordRows,z.entry,z.input] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [BitVec.add_assoc] using h.slotWords i active 0 (by decide)
  · simpa [BitVec.add_assoc] using h.keyWords i active 0 (by decide)
  · simpa [BitVec.add_assoc] using h.slotWords i active 1 (by decide)
  · simpa [BitVec.add_assoc] using h.keyWords i active 1 (by decide)
  · simpa [BitVec.add_assoc] using h.slotWords i active 2 (by decide)
  · simpa [BitVec.add_assoc] using h.keyWords i active 2 (by decide)
  · simpa [BitVec.add_assoc] using h.slotWords i active 3 (by decide)
  · simpa [BitVec.add_assoc] using h.keyWords i active 3 (by decide)
  · simpa [BitVec.add_assoc] using h.slotWords i active 4 (by decide)
  · simpa [BitVec.add_assoc] using h.keyWords i active 4 (by decide)
  · simpa [BitVec.add_assoc] using h.slotWords i active 5 (by decide)
  · simpa [BitVec.add_assoc] using h.keyWords i active 5 (by decide)

include z g ok nonempty in
theorem AtTag.compare_pc :
    (checkedKey t).rip = if (c i).hit (keys i) then base+526#64 else base+541#64 := by
  rw [checked_pc _ z.resident.live]
  have e := z.hit_iff g ok nonempty
  unfold memory at e
  simp only [e,z.position nonempty,BitVec.add_assoc]
  split <;> rfl

include z h g ok nonempty in
theorem AtTag.checked_path : Traverse fast base auth t (record t.rip compareKey (Wrapper.comparisonRows t)) (checkedKey t) := by
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Traverse.wrapper
  apply Wrapper.compare_linked (z.position nonempty) z.resident.live (h.entry.image t effect)
    h.entry.code (z.grants h g ok)
  rw [z.position nonempty,BitVec.add_assoc]
  exact (h.entry.code.code 541 (by cases fast <;> decide +kernel)).1

#print axioms AtTag.position
#print axioms AtTag.empty
#print axioms AtTag.grants
#print axioms AtTag.compare_pc
#print axioms AtTag.checked_path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
