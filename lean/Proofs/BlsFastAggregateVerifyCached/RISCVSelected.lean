import Proofs.BlsFastAggregateVerifyCached.RISCVExit
import Proofs.BlsFastAggregateVerifyCached.RISCVSelectReplay
import Proofs.BlsFastAggregateVerifyCached.Clear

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


private theorem gate_key (s : CPU) : (afterGate s).reg 10#5 = s.reg 10#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_key (p : Entry l msg dst base a) :
    (checked a).reg 10#5 = l.table.keys := by
  rw [checked,gate_key]
  exact p.capture.key.trans p.regs.key

private theorem gate_indices (s : CPU) : (afterGate s).reg 11#5 = s.reg 11#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_indices (p : Entry l msg dst base a) :
    (checked a).reg 11#5 = l.table.list.base := by
  rw [checked,gate_indices]
  exact p.capture.indices.trans p.regs.indices

private theorem gate_cache (s : CPU) : (afterGate s).reg 12#5 = s.reg 12#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_cache (p : Entry l msg dst base a) :
    (checked a).reg 12#5 = l.table.cache.base := by
  rw [checked,gate_cache]
  exact p.capture.cache.trans p.regs.cache

private theorem gate_message (s : CPU) : (afterGate s).reg 13#5 = s.reg 13#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_message (p : Entry l msg dst base a) :
    (checked a).reg 13#5 = msg.region.base := by
  rw [checked,gate_message]
  exact p.capture.message.trans p.regs.message

private theorem gate_signature (s : CPU) : (afterGate s).reg 14#5 = s.reg 14#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_signature (p : Entry l msg dst base a) :
    (checked a).reg 14#5 = l.signature := by
  rw [checked,gate_signature]
  exact p.capture.signature.trans p.regs.signature

private theorem gate_work (s : CPU) : (afterGate s).reg 15#5 = s.reg 15#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_work (p : Entry l msg dst base a) :
    (checked a).reg 15#5 = l.scratch.base := by
  rw [checked,gate_work]
  exact p.capture.work.trans p.regs.work

private theorem gate_output (s : CPU) : (afterGate s).reg 16#5 = s.reg 16#5 := by
  simp (config := {decide := true}) [afterGate,CPU.reg,CPU.put]

theorem Entry.arg_output (p : Entry l msg dst base a) :
    (checked a).reg 16#5 = l.output := by
  rw [checked,gate_output]
  exact p.capture.output.trans p.regs.output

#print axioms Entry.arg_key
#print axioms Entry.arg_indices
#print axioms Entry.arg_cache
#print axioms Entry.arg_message
#print axioms Entry.arg_signature
#print axioms Entry.arg_work
#print axioms Entry.arg_output

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
