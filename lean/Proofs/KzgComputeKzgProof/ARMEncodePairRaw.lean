import Proofs.KzgComputeKzgProof.ARMEncodeInvoke

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.FrToBytes.ARM64
open Crypto.Baseline
open Arm64 (State)
open Crypto.ARM64.Imported
open private run_call public_run from Proofs.KzgFrToBytes.ARMEqual

structure PointRun {base : Word} (c : Invocation base) (env : c.Environment)
    (es : List InstructionObservation) (v : State) : Prop where
  path : specification.scheduled c env es v
  bound : es.length ≤ 268
  result : Result c v
  allowed : ∀ e ∈ es, CallAccess (scope base c.cpu) (observedAccessEvent e)

theorem point_pair {base : Word} (a b : Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a b) : ∃ es x y, PointRun a envA es x ∧ PointRun b envB es y := by
  obtain ⟨outA, seenA, traceA, runA, boundA, resultA, rightsA⟩ := run_call a envA
  obtain ⟨outB, _, traceB, runB, boundB, resultB, rightsB⟩ := run_call b envB
  rw [← public_run same traceA traceB] at runB boundB rightsB
  exact ⟨_,outA,outB,⟨runA,boundA,resultA,rightsA⟩,⟨runB,boundB,resultB,rightsB⟩⟩

end Crypto.Kzg.FrToBytes.ARM64
