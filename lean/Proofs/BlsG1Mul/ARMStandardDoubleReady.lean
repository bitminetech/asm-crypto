import Proofs.BlsG1Mul.ARMStandardDoubleInvocation
import Proofs.BlsG1Mul.ARMStandardReplay
import Proofs.BlsG1Mul.ARMStandardDoubleView

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.BlsFp12Mul.ARM64 (view)

theorem double_view_serial {base : BitVec 64} (actual : State)
    (c : Crypto.BlsG1Double.Standard.ARM64.Invocation (doubleBase base))
    (seen : c.cpu = view (Crypto.BlsG1Double.Standard.ARM64.scopeAt (doubleBase base) actual) actual) :
    ∃ out small events, LinkedExecution base actual events out ∧
      small = view (Crypto.BlsG1Double.Standard.ARM64.scopeAt (doubleBase base) actual) out ∧
      Crypto.BlsG1Double.Standard.ARM64.Transcript (doubleBase base) c.cpu small events ∧
      Crypto.BlsG1Double.Standard.ARM64.SerialResult c small ∧
      ∀ p, ¬(Crypto.BlsG1Double.Standard.ARM64.scopeAt (doubleBase base) actual).exclusive p →
        out.mem.cells p = actual.mem.cells p := by
  obtain ⟨small, events, path, transcript, result⟩ := Crypto.BlsG1Double.Standard.ARM64.serial c
  obtain ⟨out, walk, same, frame⟩ := restore_path (embed_double path) actual seen
  exact ⟨out, small, events, walk, same, transcript, result, frame⟩


/-- Execute the real wrapper call and the scoped G1-double child. -/
theorem double_ready {base : Word} {s : State}
    (pc : s.pc = base + 136#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (code : DoubleCode base (Child.double.entered s))
    (work : Workspace (Child.double.entered s))
    (alignedReturn : ((Child.double.entered s).readReg64 .lr).toNat % 4 = 0)
    (canonical : ∀ i, Crypto.BlsG1Double.inputValue
      (Crypto.BlsG1Double.Standard.ARM64.layout (Child.double.entered s))
      (Child.double.entered s).mem i < Crypto.BlsFpNeg.modulus) :
    ∃ out events, LinkedExecution base s events out ∧
      Crypto.BlsG1Double.pointValue out.mem (s.sp+288#64) =
        Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint s.mem s.sp) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.double.entered s) out ∧
      ∀ p, ¬(doubleScope base (Child.double.entered s)).exclusive p → out.mem.cells p = s.mem.cells p := by
  let t := Child.double.entered s
  have prep : Prepared .double base s t := Child.prepared .double pc
  have active : t.status = .Running := prep.live.trans live
  let c := doubleInvocation prep active alignedReturn code work canonical
  have seen : c.cpu = view (doubleScope base t) t := rfl
  obtain ⟨out, small, childEvents, child, same, transcript, result, frame⟩ := double_view_serial t c seen
  have value := double_actual_value t out small c seen same result
  have returnFacts := restore_child_return (doubleScope base t) t out c.cpu small seen same result.caller
  have walk := (Child.replay .double pc loaded live).append child
  refine ⟨out, Child.double.events s ++ childEvents, walk, ?_, returnFacts, ?_⟩
  · have first : t.readReg64 .x0 = s.sp := by
      simpa (config := {decide := true}) only [Child.double, ite_false, BitVec.add_zero] using prep.first
    have second : t.readReg64 .x1 = s.sp + 288#64 := by
      simpa only [Child.double, ite_true] using prep.second
    change Crypto.BlsG1Double.pointValue out.mem (t.readReg64 .x1) =
      Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint t.mem (t.readReg64 .x0)) at value
    rw [first, second, prep.memory] at value
    exact value
  · intro p hp
    exact (frame p hp).trans (congrArg (fun m => m.cells p) prep.memory)

#print axioms double_ready
end Crypto.BlsG1Mul.ARM64.Standard
