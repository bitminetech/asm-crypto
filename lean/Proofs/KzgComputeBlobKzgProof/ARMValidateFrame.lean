import Proofs.KzgComputeBlobKzgProof.ARMAdmission
open private realize same_local from Proofs.KzgValidateG1.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State)
open Crypto.BlsKeyValidatePoint.ARM64 (SamePublic)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsG1Double.ARM64 (protectedRegister)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned view_point)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes inputBytes_view words_of_same_cells)

theorem validation_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound ∧ Result a u ∧ Result b v ∧
      (∀ e ∈ events, CallAccess (scopeAt base a.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (scopeAt base b.cpu) (observedAccessEvent e)) := by
  obtain ⟨_, _, events, pathA, pathB, bound, resultA, resultB⟩ :=
    paired_serial a.invocation b.invocation (same_local same)
  obtain ⟨outA, runA, valueA, accessA⟩ := realize a left pathA resultA
  obtain ⟨outB, runB, valueB, accessB⟩ := realize b right pathB resultB
  exact ⟨outA, outB, events, runA, runB, bound, valueA, valueB, accessA, accessB⟩

#print axioms validation_pair
end Crypto.KzgValidateG1.ARM64
