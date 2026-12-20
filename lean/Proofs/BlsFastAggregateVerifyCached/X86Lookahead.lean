import Proofs.BlsFastAggregateVerifyCached.X86LocateKeep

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

structure LocateAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop extends WalkAccess l msg dst base fast auth a where

  strideRead : Granted auth (rd (l.table.cache.base+8))
  offsetRead : Granted auth (rd (l.table.cache.base+16))
  lengthRead : Granted auth (rd (word a 312))
  keyHint : ∀ j, l.table.reads j → ∀ off ∈ [0,40], Granted auth (prefetch ((l.table.input j).base+off))
  slotHint : ∀ j, l.table.reads j → ∀ off ∈ [0,64,128,144],
    Granted auth (prefetch ((l.table.slot j).base+off))

variable (h : LocateAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)

include h g ok in
theorem LoopTop.left_path :
    LinkedReplay (profileWrapperFamily fast base) auth (guarded s) (record (guarded s).rip checkLeft (Wrapper.leftRows (guarded s))) (first s) := by
  have pos := g.test h.entry.inputs.valid.table
  rw [if_pos ok] at pos
  apply Wrapper.left_linked pos g.current.advance.live (h.entry.image (guarded s) g.data.effect) h.entry.code
  · intro access hit
    simp [Wrapper.leftRows,g.current.advance.sp] at hit
    subst access
    exact h.lengthRead
  · rw [pos,BitVec.add_assoc]
    exact (h.entry.code.code 373 (by cases fast <;> decide +kernel)).1

include h g ok in
theorem LoopTop.left_pair (q : LocateAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::tail) point d t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 6 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (first s) ∧ LinkedReplay (profileWrapperFamily fast base) right t e (first t) := by
  obtain ⟨e,len,v,w⟩ := g.guard_pair h.toWalkAccess q.toWalkAccess u
  have stackEq : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have equ : (record (guarded s).rip checkLeft (Wrapper.leftRows (guarded s))) = (record (guarded t).rip checkLeft (Wrapper.leftRows (guarded t))) := by
    rw [Wrapper.leftRows,Wrapper.leftRows,g.current.advance.sp,u.current.advance.sp,stackEq,
      g.test h.entry.inputs.valid.table,u.test h.entry.inputs.valid.table]
  refine ⟨_,?_,v.append (g.left_path h ok),?_⟩
  · rw [List.length_append,len];rfl
  · rw [equ]
    exact w.append (u.left_path q ok)

variable (p : LoopTop l msg base a keys n (i::j::tail) point c s)
include h p ok in
theorem LoopTop.next_path :
    LinkedReplay (profileWrapperFamily fast base) auth (first s) (record (first s).rip checkNext (Wrapper.nextRows (first s))) (second s) := by
  have pos := p.first_pc h.entry.inputs.valid.table ok
  rw [if_neg (List.cons_ne_nil _ _)] at pos
  obtain ⟨hn,_⟩ := Table.active_index (Table.drop_next p.progress)
  have r : Resident l msg a (n+1) (i::j::tail).length (first s) := p.current.advance.test
  apply Wrapper.next_linked pos r.live (h.entry.image (first s) p.data.effect) h.entry.code
  · intro access hit
    simp [Wrapper.nextRows,r.regs.cursor,r.regs.cache] at hit
    rcases hit with rfl | rfl
    · exact h.indexRead _ hn
    · exact h.countRead
  · rw [pos,BitVec.add_assoc]
    exact (h.entry.code.code 373 (by cases fast <;> decide +kernel)).1

include h p ok in
theorem LoopTop.next_pair (q : LocateAccess l msg dst base fast right b)
    (u : LoopTop l msg base b keys n (i::j::tail) point d t) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e, List.length e = 9 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (second s) ∧ LinkedReplay (profileWrapperFamily fast base) right t e (second t) := by
  obtain ⟨e,len,v,w⟩ := p.left_pair h ok q u same
  have r : Resident l msg a (n+1) (i::j::tail).length (first s) := p.current.advance.test
  have r' : Resident l msg b (n+1) (i::j::tail).length (first t) := u.current.advance.test
  have equ : (record (first s).rip checkNext (Wrapper.nextRows (first s))) = (record (first t).rip checkNext (Wrapper.nextRows (first t))) := by
    rw [Wrapper.nextRows,Wrapper.nextRows,r.regs.cursor,r'.regs.cursor,r.regs.cache,r'.regs.cache,
      p.first_pc h.entry.inputs.valid.table ok,u.first_pc h.entry.inputs.valid.table ok]
  refine ⟨_,?_,v.append (p.next_path h ok),?_⟩
  · rw [List.length_append,len];rfl
  · rw [equ]
    exact w.append (u.next_path q ok)

#print axioms LoopTop.left_path
#print axioms LoopTop.left_pair
#print axioms LoopTop.next_path
#print axioms LoopTop.next_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
