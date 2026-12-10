import Proofs.BlsG1Mul.ARMStandardLinked
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (InstructionObservation)

theorem generic_path {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution base s events t) :
    Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    have grant : Crypto.ARM64.Linked.Operation op := by
      cases form with
      | common common =>
        cases common with
        | localStep allowed => exact .localStep allowed
        | call d => exact .call d
      | pure effect => exact .pure effect
    exact @Crypto.ARM64.Linked.LinkedExecution.step Image (fun i => i.program base)
      before after op image obs grant live declared fetched ih

theorem wrapper_path {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : Crypto.ARM64.Linked.LinkedExecution (fun i : Image => i.program base) s events t) :
    LinkedExecution base s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    have grant : Operation op := by
      cases form with
      | localStep allowed => exact .common (.localStep allowed)
      | call d => exact .common (.call d)
      | pure effect => exact .pure effect
    exact @LinkedExecution.step base before after op image obs grant live declared fetched ih

theorem restore_path {base : BitVec 64} {scope : BorrowScope} {small out : State}
    {events : List InstructionObservation} (path : LinkedExecution base small events out)
    (actual : State) (seen : small = Crypto.BlsFp12Mul.ARM64.view scope actual) :
    ∃ final, LinkedExecution base actual events final ∧
      out = Crypto.BlsFp12Mul.ARM64.view scope final ∧
      ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  obtain ⟨final, walk, same, outside⟩ :=
    Crypto.BlsFp12Mul.ARM64.restore_linked_path (generic_path path) actual seen
  exact ⟨final, wrapper_path walk, same, outside⟩

#print axioms generic_path
#print axioms wrapper_path
#print axioms restore_path
end Crypto.BlsG1Mul.ARM64.Standard
