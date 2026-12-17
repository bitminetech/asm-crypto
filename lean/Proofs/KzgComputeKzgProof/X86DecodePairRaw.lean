import Proofs.KzgComputeKzgProof.X86DecodeInvoke

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.FrFromBytes.X86_64
open Crypto.Baseline
open X86
open Crypto.X86_64 (Event ReportedAccess)

structure PointRun {base : Val} (c : Invocation base) (env : c.Environment)
    (es : List Event) (v : Cpu) : Prop where
  path : specification.scheduled c env es v
  bound : es.length ≤ stepBound
  result : Result c v
  allowed : ∀ e ∈ es, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)

theorem point_pair {base : Val} (a b : Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a b) : ∃ es x y, PointRun a envA es x ∧ PointRun b envB es y := by
  by_cases hA : a.valid
  · have hB := (public_valid same).mp hA
    obtain ⟨outA, a₀, a₁, a₂, a₃, left, runA, boundA, resultA, rightsA⟩ := run_accept a hA envA
    obtain ⟨outB, b₀, b₁, b₂, b₃, right, runB, boundB, resultB, rightsB⟩ := run_accept b hB envB
    rw [← public_accept same hA hB left right] at runB boundB rightsB
    exact ⟨_,outA,outB,⟨runA,boundA,resultA,rightsA⟩,⟨runB,boundB,resultB,rightsB⟩⟩
  · have hB : ¬b.valid := fun right => hA ((public_valid same).mpr right)
    obtain ⟨outA, a₀, a₁, left, runA, boundA, resultA, rightsA⟩ := run_reject a hA envA
    obtain ⟨outB, b₀, b₁, right, runB, boundB, resultB, rightsB⟩ := run_reject b hB envB
    rw [← public_reject same hA hB left right] at runB boundB rightsB
    exact ⟨_,outA,outB,⟨runA,boundA,resultA,rightsA⟩,⟨runB,boundB,resultB,rightsB⟩⟩

end Crypto.Kzg.FrFromBytes.X86_64
