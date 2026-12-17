import Proofs.KzgComputeKzgProof.X86EncodeInvoke

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.FrToBytes.X86_64
open Crypto.Baseline
open X86
open Crypto.X86_64 (Event ReportedAccess)
open private run_call from Proofs.KzgFrToBytes.X86Equal

structure PointRun {base : Val} (c : Invocation base) (env : c.Environment)
    (es : List Event) (v : Cpu) : Prop where
  path : specification.scheduled c env es v
  bound : es.length ≤ stepBound
  result : Result c v
  allowed : ∀ e ∈ es, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)

theorem point_pair {base : Val} (a b : Invocation base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a b) : ∃ es x y, PointRun a envA es x ∧ PointRun b envB es y := by
  obtain ⟨outA, a₀, a₁, a₂, left, runA, boundA, resultA, rightsA⟩ := run_call a envA
  obtain ⟨outB, b₀, b₁, b₂, right, runB, boundB, resultB, rightsB⟩ := run_call b envB
  rw [← public_trace same left right] at runB boundB rightsB
  exact ⟨_,outA,outB,⟨runA,boundA,resultA,rightsA⟩,⟨runB,boundB,resultB,rightsB⟩⟩

end Crypto.Kzg.FrToBytes.X86_64
