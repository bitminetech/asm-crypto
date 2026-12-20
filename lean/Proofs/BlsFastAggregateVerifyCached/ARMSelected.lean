import Proofs.BlsFastAggregateVerifyCached.ARMExit
import Proofs.BlsFastAggregateVerifyCached.ARMSelectReplay
import Proofs.BlsFastAggregateVerifyCached.Clear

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


private theorem gate_key (s : State) : (afterGate s).readReg64 .x0 = s.readReg64 .x0 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_key (p : Entry l msg dst base a) :
    (checked a).readReg64 .x0 = l.table.keys := by
  rw [checked,gate_key]
  exact p.capture.key.trans p.regs.key

private theorem gate_indices (s : State) : (afterGate s).readReg64 .x1 = s.readReg64 .x1 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_indices (p : Entry l msg dst base a) :
    (checked a).readReg64 .x1 = l.table.list.base := by
  rw [checked,gate_indices]
  exact p.capture.indices.trans p.regs.indices

private theorem gate_cache (s : State) : (afterGate s).readReg64 .x2 = s.readReg64 .x2 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_cache (p : Entry l msg dst base a) :
    (checked a).readReg64 .x2 = l.table.cache.base := by
  rw [checked,gate_cache]
  exact p.capture.cache.trans p.regs.cache

private theorem gate_message (s : State) : (afterGate s).readReg64 .x3 = s.readReg64 .x3 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_message (p : Entry l msg dst base a) :
    (checked a).readReg64 .x3 = msg.region.base := by
  rw [checked,gate_message]
  exact p.capture.message.trans p.regs.message

private theorem gate_signature (s : State) : (afterGate s).readReg64 .x4 = s.readReg64 .x4 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_signature (p : Entry l msg dst base a) :
    (checked a).readReg64 .x4 = l.signature := by
  rw [checked,gate_signature]
  exact p.capture.signature.trans p.regs.signature

private theorem gate_work (s : State) : (afterGate s).readReg64 .x5 = s.readReg64 .x5 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_work (p : Entry l msg dst base a) :
    (checked a).readReg64 .x5 = l.scratch.base := by
  rw [checked,gate_work]
  exact p.capture.work.trans p.regs.work

private theorem gate_output (s : State) : (afterGate s).readReg64 .x6 = s.readReg64 .x6 := by
  simp (config := {decide := true}) [afterGate,Arm64.RegFile.read,Arm64.RegFile.write,State.readReg64,State.writeReg64,State.setPState,State.setPC]

theorem Entry.arg_output (p : Entry l msg dst base a) :
    (checked a).readReg64 .x6 = l.output := by
  rw [checked,gate_output]
  exact p.capture.output.trans p.regs.output

#print axioms Entry.arg_key
#print axioms Entry.arg_indices
#print axioms Entry.arg_cache
#print axioms Entry.arg_message
#print axioms Entry.arg_signature
#print axioms Entry.arg_work
#print axioms Entry.arg_output

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
