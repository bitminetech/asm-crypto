import Proofs.BlsFastAggregateVerifyCached.ARMStartPair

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


structure LoopRegs (l : Layout) (msg : Input l.hash l.msg) (n left : Nat) (s : State) : Prop where
  key : s.readReg64 .x19 = l.table.keys
  cursor : s.readReg64 .x20 = (l.table.index n).base
  cache : s.readReg64 .x21 = l.table.cache.base
  message : s.readReg64 .x22 = msg.region.base
  signature : s.readReg64 .x23 = l.signature
  work : s.readReg64 .x24 = l.scratch.base + 8#64
  output : s.readReg64 .x25 = l.output
  remaining : s.readReg64 .x26 = BitVec.ofNat 64 left

theorem chosen_bindings (s : State) :
    (chosen s).readReg64 .x19 = s.readReg64 .x0 ∧
    (chosen s).readReg64 .x21 = s.readReg64 .x2 ∧
    (chosen s).readReg64 .x22 = s.readReg64 .x3 ∧
    (chosen s).readReg64 .x23 = s.readReg64 .x4 ∧
    (chosen s).readReg64 .x24 = s.readReg64 .x5 + 8#64 ∧
    (chosen s).readReg64 .x25 = s.readReg64 .x6 ∧
    (chosen s).readReg64 .x26 = count s ∧
    (chosen s).readReg64 .x1 = s.readReg64 .x1 ∧ (chosen s).readReg64 .x9 = offset s := by
  simp (config := {decide := true}) [chosen,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,State.setPC,State.setMem]

theorem chosen_offset (s : State) :
    offset s = (memory (chosen s)).read64 (s.readReg64 .x1+8#64) := rfl

variable (h : Launch l msg dst base a) (fit : l.fits) (more : l.table.indices ≠ [])
include h fit more

theorem Launch.loop_regs : LoopRegs l msg 0 l.table.indices.length (seeded a) := by
  have e := h.post.preserved h.entry.inputs
    (h.entry.inputs.valid.clear_table (h.entry.before_clear.preserved h.entry.inputs h.table))

  have o : offset (checked a) = BitVec.ofNat 64 l.table.start := by
    rw [chosen_offset,h.entry.arg_indices]
    exact e.start
  obtain ⟨key,cache,message,signature,work,output,remaining,idx,skip⟩ := chosen_bindings (checked a)

  have frame := prepared_registers (initial a) (h.init_grants fit more)
  have cur := (prepare_effect (initial a) base (h.position fit more) h.room
    h.grants.1 h.grants.2.1 h.grants.2.2).2.2.2.2.1
  unfold seeded
  constructor
  · exact (frame.regs 19 (by decide)).trans (key.trans (by rw [h.entry.arg_key]))
  · rw [cur,initial,idx,skip,o,h.entry.arg_indices,constant_first]
  · exact (frame.regs 21 (by decide)).trans (cache.trans (by rw [h.entry.arg_cache]))
  · exact (frame.regs 22 (by decide)).trans (message.trans (by rw [h.entry.arg_message]))
  · exact (frame.regs 23 (by decide)).trans (signature.trans (by rw [h.entry.arg_signature]))
  · exact (frame.regs 24 (by decide)).trans (work.trans (by rw [h.entry.arg_work]))
  · exact (frame.regs 25 (by decide)).trans (output.trans (by rw [h.entry.arg_output]))
  · exact (frame.regs 26 (by decide)).trans (remaining.trans (by rw [h.entry.count_eq h.table]))

#print axioms chosen_bindings
#print axioms chosen_offset
#print axioms Launch.loop_regs

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
