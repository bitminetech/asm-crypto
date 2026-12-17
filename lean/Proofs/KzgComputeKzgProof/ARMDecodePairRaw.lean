import Proofs.KzgComputeKzgProof.ARMDecodeInvoke

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.FrFromBytes.ARM64
open Crypto.Baseline
open Arm64 (State)
open Crypto.ARM64.Imported

structure PointRun {base : Word} (c : Invocation base) (env : c.Environment)
    (es : List InstructionObservation) (v : State) : Prop where
  path : specification.scheduled c env es v
  bound : es.length ≤ 268
  result : Result c v
  allowed : ∀ e ∈ es, CallAccess (scope base c.cpu) (observedAccessEvent e)

theorem point_pair {base : Word} (a b : Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a b) : ∃ es x y, PointRun a envA es x ∧ PointRun b envB es y := by
  by_cases validA : a.valid
  · have validB := (public_valid same).mp validA
    obtain ⟨outA, a₀, a₁, a₂, a₃, left, runA, boundA, resultA, rightsA⟩ := run_accept a validA envA
    obtain ⟨outB, b₀, b₁, b₂, b₃, right, runB, boundB, resultB, rightsB⟩ := run_accept b validB envB
    rw [← public_accept same validA validB left right] at runB boundB rightsB
    exact ⟨_,outA,outB,⟨runA,boundA,resultA,rightsA⟩,⟨runB,boundB,resultB,rightsB⟩⟩
  · have validB : ¬ b.valid := fun accepts => validA ((public_valid same).mpr accepts)
    obtain ⟨outA, a₀, a₁, left, runA, boundA, resultA, rightsA⟩ := run_reject a validA envA
    obtain ⟨outB, b₀, b₁, right, runB, boundB, resultB, rightsB⟩ := run_reject b validB envB
    rw [← public_reject same validA validB left right] at runB boundB rightsB
    exact ⟨_,outA,outB,⟨runA,boundA,resultA,rightsA⟩,⟨runB,boundB,resultB,rightsB⟩⟩

end Crypto.Kzg.FrFromBytes.ARM64
