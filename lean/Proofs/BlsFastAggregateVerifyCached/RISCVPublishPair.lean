import Proofs.BlsFastAggregateVerifyCached.RISCVCommitted
import Proofs.BlsFastAggregateVerifyCached.RISCVPublishTrace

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
variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Publish (commit commit_path commitTrace store_public store_bound StoreAccess)
open Crypto.BlsKeyCacheFill (Buffers)

structure WriteAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Addr) (a : CPU) : Prop extends CompareAccess l msg dst base a where
  storeKey : ∀ i, l.table.reads i → Publish.Write a ((l.table.slot i).base + 8#64) 6
  point : Publish.Read a (temporary (stack a)).base 12
  storePoint : ∀ i, l.table.reads i → Publish.Write a ((l.table.slot i).base + 56#64) 12
  tag : ∀ i, l.table.reads i → (Access.write (l.table.slot i).base .double).permitted a.mem = true

variable (h : WriteAccess l msg dst base a) (hi : l.table.reads i)
  (z : Validated l msg base a n i j keys c point t)

include z hi h in
theorem Validated.buffers :
    Buffers (t.reg 26#5 + 8#64) (t.reg 25#5) 6 ∧
    Buffers (t.reg 26#5 + 56#64) (t.reg 2#5 + 144#64) 12 := by
  rw [z.entry,z.input,z.resident.sp]
  have room := h.entry.inputs.writes hi
  exact ⟨room.key,room.point⟩

include z hi h in
theorem Validated.publish : Replay base t (commitTrace t) (commit t) := by
  have eff := z.data.effect
  have g : StoreAccess t := by
    constructor
    · rw [z.input];exact fun j hj => retained_access eff.access _ (h.keyWords i hi j hj)
    · rw [z.entry];exact fun j hj => retained_access eff.access _ (h.storeKey i hi j hj)
    · rw [z.resident.sp];exact fun j hj => retained_access eff.access _ (h.point j hj)
    · rw [z.entry];exact fun j hj => retained_access eff.access _ (h.storePoint i hi j hj)
    · unfold Publish.tagWrite
      rw [z.entry];exact retained_access eff.access _ (h.tag i hi)
  have buf := z.buffers h hi
  exact commit_path t (h.entry.image t eff) (h.entry.code t eff) z.pc g buf.1 buf.2

include z hi h in
theorem Validated.write_pair {y : CPU} (q : WriteAccess l msg dst base b)
    (other : Validated l msg base b n i j keys d point y)
    (miss : ¬(c i).hit (keys i)) (cold : ¬(d i).hit (keys i))
    (same : a.reg 2#5 = b.reg 2#5) :
    ∃ s' t' e, List.length e ≤ 119 ∧ Replay base t e s' ∧ Replay base y e t' ∧
      Resolved l msg base a n i j keys c point s' ∧ Resolved l msg base b n i j keys d point t' := by
  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have buf := z.buffers h hi
  have eq : commitTrace t = commitTrace y :=
    store_public (z.pc.trans other.pc.symm) (z.entry.trans other.entry.symm)
      (z.input.trans other.input.symm) (z.resident.sp.trans (sp.trans other.resident.sp.symm))
      (z.status.trans other.status.symm) buf.1 buf.2
  refine ⟨_,_,_,store_bound _,z.publish h hi,?_,z.committed h.entry.inputs hi miss,
    other.committed q.entry.inputs hi cold⟩
  rw [eq]
  exact other.publish q hi

#print axioms Validated.buffers
#print axioms Validated.publish
#print axioms Validated.write_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
