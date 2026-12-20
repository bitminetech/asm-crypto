import Proofs.BlsFastAggregateVerifyCached.ARMBound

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
variable {fast : Bool}

structure WalkAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (a : State) : Prop extends Launch l msg dst base a where

  indexRead : ∀ j, j < l.table.indices.length → a.mem.canRead (l.table.index j).base 8 = true
  countRead : a.mem.canRead (l.table.cache.base+24#64) 8 = true

variable {keys : KeyTable} {c d : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}
  (h : WalkAccess l msg dst base a) (g : LoopTop l msg base fast a keys n (i::tail) point c s)

include h g in
theorem LoopTop.guard_path : LinkedExecution (imageAt base) s (guardEvents s) (guarded s) := by
  obtain ⟨hn,_⟩ := Table.active_index g.progress

  have keep : Retained a.mem s.mem := g.data.effect.access
  apply Wrapper.guard_linked s g.pc g.current.live (h.entry.image s g.data.effect)
  constructor
  · rw [g.current.regs.cursor];exact keep.reads _ _ (h.indexRead _ hn)
  · rw [g.current.regs.cache];exact keep.reads _ _ h.countRead

include h g in
theorem LoopTop.guard_pair (q : WalkAccess l msg dst base b)
    (j : LoopTop l msg base fast b keys n (i::tail) point d t)
    (sp : a.sp = b.sp) :
    ∃ e, List.length e = 4 ∧ LinkedExecution (imageAt base) s e (guarded s) ∧
      LinkedExecution (imageAt base) t e (guarded t) := by
  refine ⟨_,rfl,g.guard_path h,?_⟩

  have eq : guardEvents s = guardEvents t := by
    have st : (stack a).body = (stack b).body := by simp only [Stack.body,stack,sp]
    rw [guardEvents,guardEvents,g.pc,j.pc,g.test h.entry.inputs.valid.table,j.test h.entry.inputs.valid.table,
      g.current.sp,j.current.sp,st,g.current.regs.cursor,j.current.regs.cursor,
      g.current.regs.cache,j.current.regs.cache]
  rw [eq];exact j.guard_path q

#print axioms LoopTop.guard_path
#print axioms LoopTop.guard_pair

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
