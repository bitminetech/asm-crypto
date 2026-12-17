import Proofs.KzgComputeKzgProof.RISCVDecodeInvoke

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.FrFromBytes.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)

structure PointRun {base : Addr} (c : Invocation base) (env : c.Environment)
    (es : List (List Access)) (v : EndState) : Prop where
  path : specification.scheduled c env es v
  bound : es.length ≤ stepBound
  result : Result c v.1
  allowed : ∀ e ∈ es, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a)

theorem point_pair {base : Addr} (a b : Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a b) : ∃ es x y, PointRun a envA es x ∧ PointRun b envB es y := by
  by_cases hA : a.valid
  · have hB := (public_valid same).mp hA
    obtain ⟨outA, a₀, a₁, a₂, left, nativeA, boundA, resultA, rightsA⟩ := run_accept a hA envA
    obtain ⟨outB, b₀, b₁, b₂, right, nativeB, boundB, resultB, rightsB⟩ := run_accept b hB envB
    rw [← public_accept same hA hB left right] at nativeB boundB rightsB
    exact ⟨_,outA,outB,⟨nativeA,boundA,resultA,rightsA⟩,⟨nativeB,boundB,resultB,rightsB⟩⟩
  · have hB : ¬b.valid := fun right => hA ((public_valid same).mpr right)
    obtain ⟨outA, eventsA, left, nativeA, boundA, resultA, rightsA⟩ := run_reject a hA envA
    obtain ⟨outB, eventsB, right, nativeB, boundB, resultB, rightsB⟩ := run_reject b hB envB
    rw [← public_reject same hA hB left right] at nativeB boundB rightsB
    exact ⟨_,outA,outB,⟨nativeA,boundA,resultA,rightsA⟩,⟨nativeB,boundB,resultB,rightsB⟩⟩

end Crypto.Kzg.FrFromBytes.RISCV64
