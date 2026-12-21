import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationPrefix

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 36000
namespace Crypto.Kzg.Interpolate.X86_64
open X86
open Crypto.X86_64 (Event)
variable {profile : Profile} {base : Val} {a b : FullCall profile base}
  {x : FullEnvironment profile base a.cpu} {y : FullEnvironment profile base b.cpu}
  {log : List Event} {t : Cpu}

theorem Native.returned (run : Native a x log t) :
    Returned profile base a.cpu t := by
  obtain ⟨before,inv,scale,finish,rfl,⟨r⟩⟩ := run
  exact r.safe.1

theorem bounded_pair (left : FullEnvironment profile base a.cpu) (right : FullEnvironment profile base b.cpu)
    (shared : PublicCall a.toCall b.toCall) :
    ∃ trace l r, Native a left trace l ∧ Native b right trace r ∧
      trace.length ≤ limit (stepBound profile) := by
  obtain ⟨pre,p,q,first,second,bound⟩ := bounded_scheduled (a := a.toCall) (b := b.toCall)
    (restrictEnv left) (restrictEnv right) shared
  obtain ⟨trace,l,r,one,two,cost⟩ := paired (a := a) (b := b) (x := left) (y := right) shared first second
  refine ⟨trace,l,r,one,two,cost.trans ?_⟩
  unfold limit
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right bound _) _) _) _) _

#print axioms Native.returned
#print axioms bounded_pair
end Crypto.Kzg.Interpolate.X86_64
