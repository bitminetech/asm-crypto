import Proofs.BlsFastAggregateVerifyCached.ARMApproach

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

structure AtSlot (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (s t : State) : Prop where
  pos : t.pc = base + 292#64
  resident : Resident l msg fast a (n+1) left t
  input : t.readReg64 .x27 = (l.table.input i).base
  entry : t.readReg64 .x28 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : LocateAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)

variable (z : Arrived l msg base fast a n i (i::tail).length s t)

include g z in
theorem Arrived.slot : AtSlot l msg base fast a n i (i::tail).length s (located t) := by
  have e := g.data.table
  rw [← z.mem] at e
  obtain ⟨key,entry⟩ := z.resident.addresses e z.index
  refine ⟨?_,z.resident.place,key,entry,?_⟩
  · rw [located_pc t,z.pos,BitVec.add_assoc]
    rfl
  · rw [located_memory t,z.mem]

include g z h in
theorem Arrived.path : LinkedExecution (imageAt base) t (Wrapper.addressEvents t) (located t) := by
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Wrapper.address_linked t z.pos z.resident.live (h.entry.image t effect)
  · rw [z.resident.regs.cache]
    exact effect.access.reads _ _ h.strideRead
  · rw [z.resident.regs.cache]
    exact effect.access.reads _ _ h.offsetRead

include h g ok in
theorem LoopTop.slot_pair (q : LocateAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d t) (same : a.sp = b.sp) :
    ∃ s' t' e, List.length e ≤ 27 ∧
      LinkedExecution (imageAt base) s e s' ∧ LinkedExecution (imageAt base) t e t' ∧
      AtSlot l msg base fast a n i (i::tail).length s s' ∧
      AtSlot l msg base fast b n i (i::tail).length t t' := by
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.arrive_pair h ok q u same
  have eq : (Wrapper.addressEvents s') = (Wrapper.addressEvents t') := by
    have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
    rw [Wrapper.addressEvents,Wrapper.addressEvents,located_pc,located_pc,
      lhs.pos,rhs.pos,lhs.resident.sp,rhs.resident.sp,stackEq,
      lhs.resident.regs.cache,rhs.resident.regs.cache]
  refine ⟨_,_,_,?_,v.append (lhs.path h g),w.append ?_,lhs.slot g,rhs.slot u⟩

  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 6)
  · rw [eq]
    exact rhs.path q u

#print axioms Arrived.slot
#print axioms Arrived.path
#print axioms LoopTop.slot_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
