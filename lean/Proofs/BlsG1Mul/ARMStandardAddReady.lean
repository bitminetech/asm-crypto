import Proofs.BlsG1Mul.ARMStandardAddInvocation
import Proofs.BlsG1Mul.ARMStandardDoubleReady
import Proofs.BlsG1Mul.ARMStandardAddView
import Proofs.BlsG1Mul.ARMDoubleView

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsFp12Mul.ARM64 (view)

theorem embed_add_family {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : Crypto.BlsG1Add.Standard.ARM64.FamilyPath (addBase base) s events t) :
    LinkedExecution base s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step before after op image obs form live declared fetched rest ih =>
    have grant : Operation op := by
      cases form with
      | localStep allowed => exact .common (.localStep allowed)
      | call d => exact .common (.call d)
      | pure effect => exact .pure effect
    exact @LinkedExecution.step base before after op (.add image) obs grant live declared fetched ih


theorem add_view_serial {base : BitVec 64} (actual : State)
    (c : Crypto.BlsG1Add.Standard.ARM64.Invocation (addBase base))
    (seen : c.cpu = view (Crypto.BlsG1Add.Standard.ARM64.scopeAt (addBase base) actual) actual) :
    ∃ out small events, LinkedExecution base actual events out ∧
      small = view (Crypto.BlsG1Add.Standard.ARM64.scopeAt (addBase base) actual) out ∧
      Crypto.BlsG1Add.Standard.ARM64.SerialTranscript (addBase base) c.cpu small events ∧
      Crypto.BlsG1Add.Standard.ARM64.SerialResult c small ∧
      ∀ p, ¬(Crypto.BlsG1Add.Standard.ARM64.scopeAt (addBase base) actual).exclusive p →
        out.mem.cells p = actual.mem.cells p := by
  obtain ⟨small, events, path, transcript, result⟩ := Crypto.BlsG1Add.Standard.ARM64.serial c
  obtain ⟨out, walk, same, frame⟩ := restore_path (embed_add_family path) actual seen
  exact ⟨out, small, events, walk, same, transcript, result, frame⟩


/-- Execute the actual wrapper addition call on the accumulator and selected addend. -/
theorem add_ready {base : Word} {s : State}
    (pc : s.pc = base + 292#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (code : AddCode base (Child.add.entered s))
    (work : Workspace (Child.add.entered s))
    (alignedReturn : ((Child.add.entered s).readReg64 .lr).toNat % 4 = 0)
    (canonical : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.add.entered s))
      (Child.add.entered s).mem second i < Crypto.BlsFpNeg.modulus) :
    ∃ out events, LinkedExecution base s events out ∧
      Crypto.BlsG1Double.pointValue out.mem s.sp =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem (s.sp+288#64))
          (Crypto.BlsG1Double.readPoint s.mem (s.sp+144#64)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.add.entered s) out ∧
      ∀ p, ¬(addScope base (Child.add.entered s)).exclusive p → out.mem.cells p = s.mem.cells p := by
  let t := Child.add.entered s
  have prep : Prepared .add base s t := Child.prepared .add pc
  have active : t.status = .Running := prep.live.trans live
  let c := addInvocation prep active alignedReturn code work canonical
  have seen : c.cpu = view (addScope base t) t := rfl
  obtain ⟨out, small, childEvents, child, same, transcript, result, frame⟩ := add_view_serial t c seen
  have value := add_actual_value t out small c seen same result
  have returnFacts := Crypto.BlsG1Mul.ARM64.restore_child_return (addScope base t) t out c.cpu small seen same result.caller
  have walk := (Child.replay .add pc loaded live).append child
  refine ⟨out, Child.add.events s ++ childEvents, walk, ?_, returnFacts, ?_⟩
  · simpa only [Crypto.BlsG1Add.ARM64.layout, Crypto.BlsG1Add.Standard.ARM64.firstPoint,
      Crypto.BlsG1Add.Standard.ARM64.secondPoint, prep.first, prep.second, prep.result (by decide), prep.memory,
      Child.add, ite_true, ite_false] using value
  · intro p hp
    exact (frame p hp).trans (congrArg (fun m => m.cells p) prep.memory)

#print axioms add_ready
end Crypto.BlsG1Mul.ARM64.Standard
