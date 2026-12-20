import Proofs.BlsFastAggregateVerifyCached.X86Bound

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
open Crypto.BlsXmd.X86_64 (rd record)

structure WalkAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop extends Launch l msg dst base fast auth a where

  indexRead : ∀ j, j < l.table.indices.length → ∀ z, DataByte (rd (l.table.index j).base) z →
    canonical z = true ∧ auth.readable z
  countRead : ∀ z, DataByte (rd (l.table.cache.base+24#64)) z →
    canonical z = true ∧ auth.readable z

variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}
  (h : WalkAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s)

include h g in
theorem LoopTop.guard_path : LinkedReplay (profileWrapperFamily fast base) auth s (record s.rip guardCode (guardRows s)) (guarded s) := by
  obtain ⟨hn,_⟩ := Table.active_index g.progress

  apply Wrapper.guard_linked g.pc g.current.live (h.entry.image s g.data.effect) h.entry.code
  · intro access hit
    simp only [guardRows,g.current.regs.cursor,g.current.regs.cache,List.flatten_cons,
      List.flatten_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact h.indexRead _ hn
    · exact h.countRead
  · rw [g.pc,BitVec.add_assoc]
    exact h.target

include h g in
theorem LoopTop.guard_pair (q : WalkAccess l msg dst base fast right b)
    (j : LoopTop l msg base b keys n (i::tail) point d t)
     :
    ∃ e, List.length e = 4 ∧ LinkedReplay (profileWrapperFamily fast base) auth s e (guarded s) ∧
      LinkedReplay (profileWrapperFamily fast base) right t e (guarded t) := by
  refine ⟨_,rfl,g.guard_path h,?_⟩

  have eq : guardRows s = guardRows t := by
    rw [guardRows,guardRows,g.current.regs.cursor,j.current.regs.cursor,
      g.current.regs.cache,j.current.regs.cache]
  rw [eq,g.pc,← j.pc];exact j.guard_path q

#print axioms LoopTop.guard_path
#print axioms LoopTop.guard_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
