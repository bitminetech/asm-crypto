import Proofs.KzgInterpolate.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 36000
namespace Crypto.Kzg.Interpolate.ARM64
open Crypto.Baseline
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
variable {base : Word} {a b : FullCall base}
  {x : Context a} {y : Context b}
  {log : List InstructionObservation} {t : State}

theorem Native.returned (run : Native a x log t) :
    Returned base a.cpu t := by
  obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := run
  exact r.safe.1

theorem bounded_pair (left : Context a) (right : Context b)
    (shared : PublicCall a.toCall b.toCall) :
    ∃ trace l r, Native a left trace l ∧ Native b right trace r ∧
      trace.length ≤ limit := by
  exact paired left right shared

#print axioms Native.returned
#print axioms bounded_pair
end Crypto.Kzg.Interpolate.ARM64
