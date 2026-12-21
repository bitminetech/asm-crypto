import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationPrefix

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 36000
namespace Crypto.Kzg.Interpolate.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
variable {base : Addr} {a b : FullCall base}
  {x : FullEnvironment base a.cpu} {y : FullEnvironment base b.cpu}
  {log : List (List Access)} {t : CPU}

theorem Native.returned (run : Native a x log t) :
    Returned base a.cpu t := by
  obtain ⟨before,inv,scale,rfl,⟨r⟩⟩ := run
  exact r.safe.1

theorem Native.scheduled (run : Native a x log t) :
    Execution a x log t := run.positive

theorem bounded_pair (left : FullEnvironment base a.cpu) (right : FullEnvironment base b.cpu)
    (shared : PublicCall a.toCall b.toCall) :
    ∃ trace l r, Native a left trace l ∧ Native b right trace r ∧
      trace.length ≤ limit stepBound := by
  obtain ⟨pre,p,q,first,second,bound⟩ := bounded_scheduled (a := a.toCall) (b := b.toCall)
    left.toEnvironment right.toEnvironment shared
  obtain ⟨trace,l,r,one,two,cost⟩ := paired (a := a) (b := b) (x := left) (y := right) shared first second
  refine ⟨trace,l,r,one,two,cost.trans ?_⟩
  unfold limit
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right bound _) _) _) _) _

#print axioms Native.returned
#print axioms Native.scheduled
#print axioms bounded_pair
end Crypto.Kzg.Interpolate.RISCV64
