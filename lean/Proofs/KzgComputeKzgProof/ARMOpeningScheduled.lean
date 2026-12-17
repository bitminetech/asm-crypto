import Proofs.KzgComputeKzgProof.ARMOpeningCaller
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Arm64 (State)
open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.ARM64.Linked (LinkedSchedule)
open private paired_local realize from Proofs.KzgProofImpl.ARMEqual
theorem point_pair {base : Address} (a b : Call base) (left : a.Environment) (right : b.Environment)
    (same : SameCaller a b) :
    ∃ u v events, LinkedSchedule (imageAt base) left 0 a.cpu events u ∧
      LinkedSchedule (imageAt base) right 0 b.cpu events v ∧
      events.length ≤ instructionBound ⟨a.localCPU⟩ ∧ ScheduledResult a u ∧ ScheduledResult b v ∧
      (∀ e ∈ events, CallAccess (scopeAt a.cpu a.rom) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (scopeAt b.cpu b.rom) (observedAccessEvent e)) := by
  obtain ⟨_,_,events,one,two,bound,ra,rb⟩ := paired_local a b same
  obtain ⟨outA,runA,valueA,l⟩ := realize a left one ra (path_platform one)
  obtain ⟨outB,runB,valueB,r⟩ := realize b right two rb (path_platform two)
  exact ⟨outA, outB, events, runA, runB, bound, valueA, valueB,l,r⟩

#print axioms point_pair
end Crypto.Kzg.ProofImpl.ARM64
