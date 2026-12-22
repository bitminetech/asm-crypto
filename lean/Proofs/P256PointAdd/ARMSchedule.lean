import Proofs.P256PointAdd.ARMTransfer

namespace Crypto.P256.PointAdd.ARM64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- The executions of the consecutive arithmetic calls after the input has
    been copied to the local frame. -/
inductive CallSequence (base : BitVec 64) :
    List CallIndex → State → List InstructionObservation → State → Prop where
  | nil (s : State) : CallSequence base [] s [] s
  | cons {i remaining s t rest} {words : Words}
      (geometry : SlotGeometry s)
      (modulus : (readLimbs s.mem (s.readReg64 .x28)).value = prime)
      (head : LinkedExecution (imageAt base) s (fieldEvents i s) (performed i s))
      (effect : Returned base i s (performed i s) words)
      (tail : CallSequence base remaining (performed i s) rest t) :
      CallSequence base (i :: remaining) s (fieldEvents i s ++ rest) t

theorem call_sequence_values {base : BitVec 64} {indices : List CallIndex} {s t : State} {events}
    (run : CallSequence base indices s events t) :
    values t = (indices.map operation).foldl (step evalResidue) (values s) := by
  induction run with
  | nil => rfl
  | cons geometry modulus _ effect _ ih =>
    simpa only [List.map_cons, List.foldl_cons, field_step geometry modulus effect] using ih

theorem call_sequence_frame {base : BitVec 64} {indices : List CallIndex} {s t : State} {events}
    (run : CallSequence base indices s events t) :
    t.sp = s.sp ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x27 = s.readReg64 .x27 ∧ t.readReg64 .x28 = s.readReg64 .x28 := by
  induction run with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ _ effect _ ih =>
    exact ⟨ih.1.trans effect.stack, ih.2.1.trans effect.output,
      ih.2.2.1.trans effect.coefficientAddress, ih.2.2.2.trans effect.modulusAddress⟩

theorem linked_schedule (base : BitVec 64) {s t : State} {events} (first second : Point Montgomery)
    (run : CallSequence base (List.finRange 43) s events t)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (b : values s 14 = coefficient.raw.val) :
    finish (values t) = ⟨(reference first second).x.raw.val, (reference first second).y.raw.val, (reference first second).z.raw.val⟩ := by
  have operations : (List.finRange 43).map operation = schedule := by decide +kernel
  rw [call_sequence_values run, operations]
  exact scheduled_residue (values s) first second firstX firstY firstZ secondX secondY secondZ b

end Crypto.P256.PointAdd.ARM64
