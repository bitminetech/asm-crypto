import Proofs.BlsFastAggregateVerifyCached.RISCVBound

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

structure WalkAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : CPU) : Prop extends Launch l msg dst base a where

  indexRead : ∀ j, j < l.table.indices.length →
    (Access.read (l.table.index j).base .double).permitted a.mem = true
  countRead : (Access.read (l.table.cache.base+24) .double).permitted a.mem = true

variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}
  (h : WalkAccess l msg dst base a) (g : LoopTop l msg base a keys n (i::tail) point c s)

include h g in
theorem LoopTop.guard_path : Replay base s (guardLog s) (guarded s) := by
  obtain ⟨hn,_⟩ := Table.active_index g.progress

  have keep : Retained a.mem s.mem := g.data.effect.access
  apply Wrapper.guard_linked s g.pc (h.entry.image s g.data.effect) (h.entry.code s g.data.effect)
  apply Wrapper.GuardAccess.grants
  have idx : s.reg 18 = (l.table.index n).base := g.current.regs.cursor
  have cc : s.reg 19 = l.table.cache.base := g.current.regs.cache
  constructor
  · rw [idx];exact retained_access keep _ (h.indexRead _ hn)
  · rw [cc];exact retained_access keep _ h.countRead

include h g in
theorem LoopTop.guard_pair (q : WalkAccess l msg dst base b)
    (j : LoopTop l msg base b keys n (i::tail) point d t)
     :
    ∃ e, List.length e = 4 ∧ Replay base s e (guarded s) ∧
      Replay base t e (guarded t) := by
  refine ⟨_,rfl,g.guard_path h,?_⟩

  have eq : guardLog s = guardLog t := by
    have c1 : s.reg 18 = t.reg 18 := g.current.regs.cursor.trans j.current.regs.cursor.symm
    have c2 : s.reg 19 = t.reg 19 := g.current.regs.cache.trans j.current.regs.cache.symm
    rw [guardLog,guardLog,g.pc,j.pc,c1,c2]
  rw [eq];exact j.guard_path q

#print axioms LoopTop.guard_path
#print axioms LoopTop.guard_pair

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
