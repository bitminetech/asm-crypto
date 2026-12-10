import Proofs.BlsG1Mul.ARMStandardDoubleInvocation
import Proofs.BlsG1Mul.ARMStandardGrants

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (InstructionObservation)

theorem Workspace.after {base : Word} {s out : State} {events : List InstructionObservation}
    (work : Workspace s) (run : LinkedExecution base s events out) (stack : out.sp = s.sp) :
    Workspace out := by
  have region : activeStack out = activeStack s := by simp [activeStack, stack]
  refine ⟨region ▸ work.valid, ?_, ?_, ?_, ?_⟩
  · intro p hit
    exact run.keeps_read p 1 (work.read p (region ▸ hit))
  · intro p hit
    rw [run.keeps_write]
    exact work.write p (region ▸ hit)
  · simpa only [State.spAligned, stack] using work.aligned
  · simpa only [stack] using work.pointAligned

#print axioms Workspace.after
end Crypto.BlsG1Mul.ARM64.Standard
