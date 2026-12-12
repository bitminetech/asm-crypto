import Proofs.KzgValidateG1.ARMEqual
import Proofs.BlsKeyValidate.ARMFPCR

namespace Crypto.KzgValidateG1.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsKeyValidate.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsKeyValidatePoint.ARM64 (SamePublic)
open Crypto.ARM64.Linked (LinkedSchedule Operation)
open Crypto.ARM64.CallFrame (State)
open Crypto.ChaCha20.ARM64 (execute)

theorem referenceWithFPCR {base : Address} (c : Call base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ instructionBound ∧ Result c out := by
  obtain ⟨out, events, execution, bound, result, _⟩ := kzg_validate_g1.equal.referenceAndSafety c env
  exact ⟨out, events, lift_schedule execution fpcr, bound, result⟩

theorem pairedWithFPCR {base : Address} {a b : Call base}
    (left : a.Environment) (right : b.Environment) (same : SamePublic a.cpu b.cpu)
    (leftFPCR rightFPCR : BitVec 32) :
    ∃ u v events, FramedSchedule (imageAt base) left modelStep (modelEnvironment left) 0
        ⟨a.cpu, leftFPCR⟩ events ⟨u, leftFPCR⟩ ∧
      FramedSchedule (imageAt base) right modelStep (modelEnvironment right) 0
        ⟨b.cpu, rightFPCR⟩ events ⟨v, rightFPCR⟩ ∧
      events.length ≤ instructionBound ∧ Result a u ∧ Result b v := by
  obtain ⟨u, v, events, runA, runB, bounded, resultA, resultB⟩ :=
    scheduled_pair a b left right same
  exact ⟨u, v, events, lift_schedule runA leftFPCR, lift_schedule runB rightFPCR, bounded, resultA, resultB⟩

#print axioms referenceWithFPCR
#print axioms pairedWithFPCR

end Crypto.KzgValidateG1.ARM64
