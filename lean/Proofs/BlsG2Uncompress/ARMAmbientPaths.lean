import Proofs.BlsG2Uncompress.ARMAmbientView
import Proofs.BlsFp12Mul.ARMViewReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)

theorem view_same {a b : State} (sa sb : BorrowScope) (h : SamePublic a b) :
    SamePublic (view sa a) (view sb b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h.stack
  · simpa only [input, Crypto.BlsFp12Mul.ARM64.view_reg] using h.inputAddress
  · simpa only [output, Crypto.BlsFp12Mul.ARM64.view_reg] using h.outputAddress
  · simpa only [Crypto.BlsFp12Mul.ARM64.view_reg] using h.returnAddress
  · simpa only [inputBytes_view] using h.encoding

theorem ambient_pair_paths {base : Address} (a b : AmbientInvocation base)
    (same : SamePublic a.cpu b.cpu) :
    ∃ smallA smallB fullA fullB events,
      events.length ≤ pairedBound ∧
      LinkedExecution (imageAt base) a.cpu events fullA ∧
      LinkedExecution (imageAt base) b.cpu events fullB ∧
      LinkedExecution (imageAt base) (ambientInvocation a).cpu events smallA ∧
      LinkedExecution (imageAt base) (ambientInvocation b).cpu events smallB ∧
      smallA = view (scope base a.cpu) fullA ∧
      smallB = view (scope base b.cpu) fullB ∧
      SerialResult (ambientInvocation a) smallA ∧ SerialResult (ambientInvocation b) smallB ∧
      (∀ e ∈ events, CallAccess (scope base a.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (scope base b.cpu) (observedAccessEvent e)) ∧
      (∀ p, ¬(scope base a.cpu).exclusive p → fullA.mem.cells p = a.cpu.mem.cells p) ∧
      (∀ p, ¬(scope base b.cpu).exclusive p → fullB.mem.cells p = b.cpu.mem.cells p) := by
  let va := ambientInvocation a
  let vb := ambientInvocation b
  have sameView : SamePublic va.cpu vb.cpu := view_same _ _ same
  obtain ⟨smallA, smallB, events, bound, runA, runB, resultA, resultB⟩ := paired_serial va vb sameView
  have ownedA := runA.borrowed_accesses va.permissions
  have ownedB := runB.borrowed_accesses vb.permissions
  obtain ⟨fullA, pathA, viewA, frameA⟩ := restore_linked_path runA a.cpu rfl
  obtain ⟨fullB, pathB, viewB, frameB⟩ := restore_linked_path runB b.cpu rfl
  exact ⟨smallA, smallB, fullA, fullB, events, bound, pathA, pathB, runA, runB, viewA, viewB,
    resultA, resultB, by simpa only [scope_view] using ownedA,
    by simpa only [scope_view] using ownedB, frameA, frameB⟩

#print axioms view_same
#print axioms ambient_pair_paths

end Crypto.BlsG2Uncompress.ARM64
