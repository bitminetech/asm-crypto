import Proofs.BlsFastAggregateVerifyCached.ARMHintPair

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

structure Arrived (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (fast : Bool) (a : State) (n i left : Nat) (s t : State) : Prop where
  pos : t.pc = base + 268#64
  resident : Resident l msg fast a (n+1) left t
  index : t.readReg64 .x9 = BitVec.ofNat 64 i
  mem : memory t = memory s

variable (h : LocateAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)
variable (p : LoopTop l msg base fast a keys n (i::j::tail) point c s)

include p in
theorem LoopTop.after_hint (v : l.table.Valid) (within : i < l.table.count) (valid : j < l.table.count) :
    Arrived l msg base fast a n i (i::j::tail).length s (hinted (second s)) := by
  refine ⟨?_,p.second_regs.hint,?_,?_⟩
  · rw [Wrapper.hint_pc,p.second_pc v within,if_pos valid,BitVec.add_assoc]
    rfl
  · rw [hint_index,second_index,p.accessed]
  · rw [hint_memory,second_memory]

include p in
theorem LoopTop.without_hint (v : l.table.Valid) (within : i < l.table.count) (out : ¬ j < l.table.count) :
    Arrived l msg base fast a n i (i::j::tail).length s (second s) := by
  refine ⟨?_,p.second_regs,?_,second_memory _⟩
  · rw [p.second_pc v within,if_neg out]
  · rw [second_index,p.accessed]

theorem LoopTop.last (u : LoopTop l msg base fast a keys n (i::[]) point c s) (v : l.table.Valid) (within : i < l.table.count) :
    Arrived l msg base fast a n i (i::[]).length s (first s) := by
  refine ⟨?_,u.current.advance.test,?_,first_memory _⟩
  · rw [u.first_pc v within,if_pos rfl]
  · rw [first_index,u.accessed]

include h g ok in
theorem LoopTop.arrive_pair (q : LocateAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d t) (same : a.sp = b.sp) :
    ∃ s' t' e, List.length e ≤ 21 ∧
      LinkedExecution (imageAt base) s e s' ∧ LinkedExecution (imageAt base) t e t' ∧
      Arrived l msg base fast a n i (i::tail).length s s' ∧
      Arrived l msg base fast b n i (i::tail).length t t' := by
  have v := h.entry.inputs.valid.table
  cases tail with
  | nil =>
    obtain ⟨e,len,lrun,rrun⟩ := g.left_pair h ok q u same
    exact ⟨_,_,_,by rw [len];decide,lrun,rrun,g.last v ok,u.last v ok⟩
  | cons j rest =>
    obtain ⟨e,len,lrun,rrun⟩ := g.next_pair h ok q u same
    by_cases valid : j < l.table.count
    · obtain ⟨f,count,left,right⟩ := g.hint_pair h ok valid q u same
      refine ⟨_,_,_,?_,lrun.append left,rrun.append right,
        g.after_hint v ok valid,u.after_hint v ok valid⟩
      rw [List.length_append,len,count]
    · exact ⟨_,_,_,by rw [len];decide,lrun,rrun,
        g.without_hint v ok valid,u.without_hint v ok valid⟩

#print axioms LoopTop.after_hint
#print axioms LoopTop.without_hint
#print axioms LoopTop.last
#print axioms LoopTop.arrive_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
