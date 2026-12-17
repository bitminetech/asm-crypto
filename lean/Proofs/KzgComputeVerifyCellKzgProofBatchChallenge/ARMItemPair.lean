import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMInvoked
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : State} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}

theorem paired {stk : Region}
    (space : Allocation b q stk fixed)
    (left right : BorrowEnvironment (ownership b stk fixed) (fun _ => True)) (ta tb : Nat)
    (level : s.sp = t.sp)
    (one : Launch s v u j.site.call base) (two : Launch t z w j.site.call base)
    (a : Pending base b q j i.val v) (d : Pending base b q j i.val z)
    (h : j.Admitted b q stk fixed base u i)
    (g : j.Admitted b q stk fixed base w i)
    : ∃ es x y, Invoked base space left ta u j i es x ∧
        Invoked base space right tb w j i es y := by
  have sp : u.sp = w.sp := by rw [one.frame.level,two.frame.level,level]
  have link := one.link.trans two.link.symm
  cases j with
  | commit =>
    obtain ⟨es,x,y,rx,ry⟩ := PointEntry.paired h g space left right ta tb sp link
    exact ⟨es,x,y,.commit h rx,.commit g ry⟩
  | proof =>
    obtain ⟨es,x,y,rx,ry⟩ := PointEntry.paired h g space left right ta tb sp link
    exact ⟨es,x,y,.proof h rx,.proof g ry⟩
  | cell =>
    have count := (one.second.trans a.args.2.1).trans (two.second.trans d.args.2.1).symm
    obtain ⟨es,x,y,rx,ry⟩ := ParseEntry.paired h g space left right ta tb sp count link
    exact ⟨_,x,y,.cell h rx,.cell g ry⟩

#print axioms paired
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
