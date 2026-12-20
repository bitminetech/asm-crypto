import Proofs.BlsFastAggregateVerifyCached.RISCVStartPair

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


structure LoopRegs (l : Layout) (msg : Input l.hash l.msg) (n left : Nat) (s : CPU) : Prop where
  key : s.reg 9#5 = l.table.keys
  cursor : s.reg 18#5 = (l.table.index n).base
  cache : s.reg 19#5 = l.table.cache.base
  message : s.reg 20#5 = msg.region.base
  signature : s.reg 21#5 = l.signature
  work : s.reg 22#5 = l.scratch.base + 8#64
  output : s.reg 23#5 = l.output
  remaining : s.reg 24#5 = BitVec.ofNat 64 left

theorem chosen_bindings (s : CPU) :
    (chosen s).reg 9#5 = s.reg 10#5 ∧
    (chosen s).reg 19#5 = s.reg 12#5 ∧
    (chosen s).reg 20#5 = s.reg 13#5 ∧
    (chosen s).reg 21#5 = s.reg 14#5 ∧
    (chosen s).reg 22#5 = s.reg 15#5 + 8#64 ∧
    (chosen s).reg 23#5 = s.reg 16#5 ∧
    (chosen s).reg 24#5 = count s ∧
    (chosen s).reg 11#5 = s.reg 11#5 ∧ (chosen s).reg 5#5 = offset s := by
  simp (config := {decide := true}) [chosen,CPU.reg,CPU.put]

theorem chosen_offset (s : CPU) :
    offset s = (memory (chosen s)).read64 (s.reg 11#5+8#64) := rfl

variable (h : Launch l msg dst base a) (fit : l.fits) (more : l.table.indices ≠ [])
include h fit more

theorem Launch.loop_regs : LoopRegs l msg 0 l.table.indices.length (seeded a) := by
  have e := h.post.preserved h.entry.inputs
    (h.entry.inputs.valid.clear_table (h.entry.before_clear.preserved h.entry.inputs h.table))

  have o : offset (checked a) = BitVec.ofNat 64 l.table.start := by
    rw [chosen_offset,h.entry.arg_indices]
    exact e.start
  obtain ⟨key,cache,message,signature,work,output,remaining,idx,skip⟩ := chosen_bindings (checked a)

  have frame := (prepare_effect (initial a) base (h.position fit more) h.room).2.2
  unfold seeded
  constructor
  · rw [frame.key,initial,key,h.entry.arg_key]
  · rw [frame.cursor,initial,idx,skip,o,h.entry.arg_indices,constant_first]
  · rw [frame.cache,initial,cache,h.entry.arg_cache]
  · rw [frame.message,initial,message,h.entry.arg_message]
  · rw [frame.signature,initial,signature,h.entry.arg_signature]
  · rw [frame.work,initial,work,h.entry.arg_work]
  · rw [frame.output,initial,output,h.entry.arg_output]
  · rw [frame.remaining,initial,remaining,h.entry.count_eq h.table]

#print axioms chosen_bindings
#print axioms chosen_offset
#print axioms Launch.loop_regs

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
