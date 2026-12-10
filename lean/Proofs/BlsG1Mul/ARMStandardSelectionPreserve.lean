import Proofs.BlsG1Mul.ARMStandardSelectionResources

set_option autoImplicit false
set_option maxRecDepth 14000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.ARM64.Imported (InstructionObservation)

theorem SelectionResources.after {base : BitVec 64} {s out : State} {events : List InstructionObservation}
    (res : SelectionResources s) (run : LinkedExecution base s events out)
    (stack : out.sp = s.sp) (point : out.readReg64 .x20 = s.readReg64 .x20)
    (scalar : out.readReg64 .x22 = s.readReg64 .x22) : SelectionResources out := by
  have active : activeStack out = activeStack s := by simp [activeStack, stack]
  have src : sourceRegion out = sourceRegion s := by simp [sourceRegion, point]
  have key : scalarRegion out = scalarRegion s := by simp [scalarRegion, scalar]
  refine ⟨src ▸ res.pointValid, by rw [active,src]; exact res.pointAway, ?_,
    key ▸ res.scalarValid, by rw [active,key]; exact res.scalarAway, ?_⟩
  · intro p hit
    exact run.keeps_read p 1 (res.pointRead p (src ▸ hit))
  · intro p hit
    exact run.keeps_read p 1 (res.scalarRead p (key ▸ hit))

#print axioms SelectionResources.after
end Crypto.BlsG1Mul.ARM64.Standard
