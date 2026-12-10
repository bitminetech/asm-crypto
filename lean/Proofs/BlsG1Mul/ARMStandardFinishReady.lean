import Proofs.BlsG1Mul.ARMStandardFinishInvocation
import Proofs.BlsG1Mul.ARMStandardAddReady

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view)

/-- Execute the actual wrapper addition call on the accumulator and selected addend. -/
theorem finish_ready {base : Word} {s : State}
    (pc : s.pc = base + 404#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (code : AddCode base (Child.finish.entered s))
    (work : Workspace (Child.finish.entered s))
    (alignedReturn : ((Child.finish.entered s).readReg64 .lr).toNat % 4 = 0)
    (output : FinishOutput base (Child.finish.entered s))
    (canonical : ∀ second i, Crypto.BlsG1Add.inputValue
      (Crypto.BlsG1Add.ARM64.layout (Child.finish.entered s))
      (Child.finish.entered s).mem second i < Crypto.BlsFpNeg.modulus) :
    ∃ out events, LinkedExecution base s events out ∧
      Crypto.BlsG1Double.pointValue out.mem (s.readReg64 .x19) =
        Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint s.mem s.sp)
          (Crypto.BlsG1Double.readPoint s.mem (s.sp+144#64)) ∧
      Crypto.BlsG1Double.ARM64.ReturnFacts (Child.finish.entered s) out ∧
      ∀ p, ¬(addScope base (Child.finish.entered s)).exclusive p → out.mem.cells p = s.mem.cells p := by
  let t := Child.finish.entered s
  have prep : Prepared .finish base s t := Child.prepared .finish pc
  have active : t.status = .Running := prep.live.trans live
  let c := finishInvocation prep active alignedReturn code work output canonical
  have seen : c.cpu = view (addScope base t) t := rfl
  obtain ⟨out, small, childEvents, child, same, transcript, result, frame⟩ := add_view_serial t c seen
  have value := add_actual_value t out small c seen same result
  have returnFacts := Crypto.BlsG1Mul.ARM64.restore_child_return (addScope base t) t out c.cpu small seen same result.caller
  have walk := (Child.replay .finish pc loaded live).append child
  refine ⟨out, Child.finish.events s ++ childEvents, walk, ?_, returnFacts, ?_⟩
  · have first : t.readReg64 .x0 = s.sp := by
      simpa (config := {decide := true}) only [ite_false, BitVec.add_zero] using prep.first
    have second : t.readReg64 .x1 = s.sp + 144#64 := by
      simpa (config := {decide := true}) using prep.second
    have dest : t.readReg64 .x2 = s.readReg64 .x19 := by
      simpa (config := {decide := true}) using prep.result (by decide)
    change Crypto.BlsG1Double.pointValue out.mem (t.readReg64 .x2) =
      Crypto.BlsG1Add.reference (Crypto.BlsG1Double.readPoint t.mem (t.readReg64 .x0))
        (Crypto.BlsG1Double.readPoint t.mem (t.readReg64 .x1)) at value
    rw [first,second,dest,prep.memory] at value
    exact value
  · intro p hp
    exact (frame p hp).trans (congrArg (fun m => m.cells p) prep.memory)

#print axioms finish_ready
end Crypto.BlsG1Mul.ARM64.Standard
