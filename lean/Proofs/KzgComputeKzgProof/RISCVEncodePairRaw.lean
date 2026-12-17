import Proofs.KzgComputeKzgProof.RISCVEncodeInvoke

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.FrToBytes.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open private run_call from Proofs.KzgFrToBytes.RISCVEqual

structure PointRun {base : Addr} (c : Invocation base) (env : c.Environment)
    (es : List (List Access)) (v : EndState) : Prop where
  path : specification.scheduled c env es v
  bound : es.length ≤ stepBound
  result : Result c v.1
  allowed : ∀ e ∈ es, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a)

theorem point_pair {base : Addr} (a b : Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a b) : ∃ es x y, PointRun a envA es x ∧ PointRun b envB es y := by
  obtain ⟨outA, a₀, a₁, a₂, a₃, a₄, left, nativeA, boundA, resultA, rightsA⟩ := run_call a envA
  obtain ⟨outB, b₀, b₁, b₂, b₃, b₄, right, nativeB, boundB, resultB, rightsB⟩ := run_call b envB
  rw [← public_trace same left right] at nativeB boundB rightsB
  exact ⟨_,outA,outB,⟨nativeA,boundA,resultA,rightsA⟩,⟨nativeB,boundB,resultB,rightsB⟩⟩

end Crypto.Kzg.FrToBytes.RISCV64
