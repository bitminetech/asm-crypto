import Proofs.BlsFastAggregateVerifyCached.X86Approach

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

structure AtSlot (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (s t : Cpu) : Prop where
  pos : t.rip = base + 400#64
  resident : Resident l msg a (n+1) left t
  input : t.regs.get .r14 = (l.table.input i).base
  entry : t.regs.get .r15 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : LocateAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)

variable (z : Arrived l msg base a n i (i::tail).length s t)

include g z in
theorem Arrived.slot : AtSlot l msg base a n i (i::tail).length s (located t) := by
  have e := g.data.table
  rw [← z.mem] at e
  obtain ⟨key,entry⟩ := z.resident.addresses e z.index
  refine ⟨?_,z.resident.place,key,entry,?_⟩
  · rw [located_pc t z.resident.live,z.pos,BitVec.add_assoc]
    rfl
  · rw [located_memory t z.resident.live,z.mem]

include g z h in
theorem Arrived.path : LinkedReplay (locateFamily fast base) auth t (record t.rip addresses (addressRows t)) (located t) := by
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply address_linked z.pos z.resident.live (h.entry.image t effect) h.entry.code
  intro access hit
  simp [addressRows,z.resident.regs.cache] at hit
  rcases hit with rfl | rfl
  · exact h.strideRead
  · exact h.offsetRead

include h g ok in
theorem LoopTop.slot_pair (q : LocateAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ s' t' e, List.length e ≤ 27 ∧
      Traverse fast base auth s e s' ∧ Traverse fast base right t e t' ∧
      AtSlot l msg base a n i (i::tail).length s s' ∧
      AtSlot l msg base b n i (i::tail).length t t' := by
  obtain ⟨s',t',e,len,v,w,lhs,rhs⟩ := g.arrive_pair h ok q u same
  have eq : (record s'.rip addresses (addressRows s')) = (record t'.rip addresses (addressRows t')) := by
    rw [addressRows,addressRows,lhs.pos,rhs.pos,lhs.resident.regs.cache,rhs.resident.regs.cache]
  refine ⟨_,_,_,?_,v.append (.locate (lhs.path h g)),w.append (.locate ?_),lhs.slot g,rhs.slot u⟩

  · rw [List.length_append]
    exact Nat.add_le_add len (by exact le_refl 6)
  · rw [eq]
    exact rhs.path q u

#print axioms Arrived.slot
#print axioms Arrived.path
#print axioms LoopTop.slot_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
