import Proofs.BlsFastAggregateVerifyCached.ARMLocateKeep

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

structure LocateAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop extends WalkAccess l msg dst base a where

  strideRead : a.mem.canRead (l.table.cache.base+8#64) 8 = true
  offsetRead : a.mem.canRead (l.table.cache.base+16#64) 8 = true

variable (h : LocateAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s) (ok : i < l.table.count)

include h g ok in
theorem LoopTop.left_path :
    LinkedExecution (imageAt base) (guarded s) (Wrapper.leftEvents (guarded s)) (first s) := by
  have pos := g.test h.entry.inputs.valid.table
  rw [if_pos ok] at pos
  exact Wrapper.left_linked _ pos g.current.advance.live (h.entry.image (guarded s) g.data.effect)

include h g ok in
theorem LoopTop.left_pair (q : LocateAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::tail) point d t) (same : a.sp = b.sp) :
    ∃ e, List.length e = 6 ∧ LinkedExecution (imageAt base) s e (first s) ∧ LinkedExecution (imageAt base) t e (first t) := by
  obtain ⟨e,len,v,w⟩ := g.guard_pair h.toWalkAccess q.toWalkAccess u same
  have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have equ : (Wrapper.leftEvents (guarded s)) = (Wrapper.leftEvents (guarded t)) := by
    change Crypto.BlsExpandMessageXmd.ARM64.observations (guarded s).pc (guarded s).sp
      (first s).pc [[]] = Crypto.BlsExpandMessageXmd.ARM64.observations (guarded t).pc
      (guarded t).sp (first t).pc [[]]
    rw [g.first_pc h.entry.inputs.valid.table ok,u.first_pc h.entry.inputs.valid.table ok,
      g.current.advance.sp,u.current.advance.sp,stackEq,g.test h.entry.inputs.valid.table,
      u.test h.entry.inputs.valid.table]
  refine ⟨_,?_,v.append (g.left_path h ok),?_⟩
  · rw [List.length_append,len];rfl
  · rw [equ]
    exact w.append (u.left_path q ok)

variable (p : LoopTop l msg base fast a keys n (i::j::tail) point c s)
include h p ok in
theorem LoopTop.next_path :
    LinkedExecution (imageAt base) (first s) (Wrapper.nextEvents (first s)) (second s) := by
  have pos := p.first_pc h.entry.inputs.valid.table ok
  rw [if_neg (List.cons_ne_nil _ _)] at pos
  obtain ⟨hn,_⟩ := Table.active_index (Table.drop_next p.progress)
  have r : Resident l msg fast a (n+1) (i::j::tail).length (first s) := p.current.advance.test
  apply Wrapper.next_linked _ pos r.live (h.entry.image (first s) p.data.effect)
  rw [r.regs.cursor]
  exact p.data.effect.access.reads _ _ (h.indexRead _ hn)

include h p ok in
theorem LoopTop.next_pair (q : LocateAccess l msg dst base b)
    (u : LoopTop l msg base fast b keys n (i::j::tail) point d t) (same : a.sp = b.sp) :
    ∃ e, List.length e = 9 ∧ LinkedExecution (imageAt base) s e (second s) ∧ LinkedExecution (imageAt base) t e (second t) := by
  obtain ⟨e,len,v,w⟩ := p.left_pair h ok q u same
  have r : Resident l msg fast a (n+1) (i::j::tail).length (first s) := p.current.advance.test
  have r' : Resident l msg fast b (n+1) (i::j::tail).length (first t) := u.current.advance.test
  have equ : (Wrapper.nextEvents (first s)) = (Wrapper.nextEvents (first t)) := by
    have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
    rw [Wrapper.nextEvents,Wrapper.nextEvents]
    change Crypto.BlsExpandMessageXmd.ARM64.observations _ _ (second s).pc _ =
      Crypto.BlsExpandMessageXmd.ARM64.observations _ _ (second t).pc _
    rw [p.second_pc h.entry.inputs.valid.table ok,u.second_pc h.entry.inputs.valid.table ok,
      r.sp,r'.sp,stackEq,r.regs.cursor,r'.regs.cursor,p.first_pc h.entry.inputs.valid.table ok,
      u.first_pc h.entry.inputs.valid.table ok]
  refine ⟨_,?_,v.append (p.next_path h ok),?_⟩
  · rw [List.length_append,len];rfl
  · rw [equ]
    exact w.append (u.next_path q ok)

#print axioms LoopTop.left_path
#print axioms LoopTop.left_pair
#print axioms LoopTop.next_path
#print axioms LoopTop.next_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
