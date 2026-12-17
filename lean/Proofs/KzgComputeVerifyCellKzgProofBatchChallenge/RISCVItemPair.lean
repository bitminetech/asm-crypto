import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVInvoked
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.SailPort

namespace Iteration
variable {s t v u w z : CPU} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}

theorem paired {stk : Region}
    (space : Allocation b q stk fixed)
    (left right : Crypto.RISCV64.MemorySchedule (ownership b stk fixed).protected) (ta tb : Nat)
    (level : s.reg 2#5 = t.reg 2#5)
    (one : Launch s v u j.site.call base) (two : Launch t z w j.site.call base)
    (a : Pending base b q j i.val v) (d : Pending base b q j i.val z)
    (h : j.Admitted b q stk fixed base u i)
    (g : j.Admitted b q stk fixed base w i)
    (l : ParseEntry.Context b stk fixed u) (r : ParseEntry.Context b stk fixed w)
    : ∃ es x y m n, Invoked base space left ta u l j i es x m ∧
        Invoked base space right tb w r j i es y n := by
  have sp : u.reg 2#5 = w.reg 2#5 := by rw [one.frame.level,two.frame.level,level]
  have link := one.link.trans two.link.symm
  cases j with
  | commit =>
    obtain ⟨es,m,n,x,y,rx,ry⟩ := PointEntry.paired h g space left right ta tb sp link l.ram l.board r.board l.initial r.initial
    exact ⟨es,x,y,m,n,.commit h rx,.commit g ry⟩
  | proof =>
    obtain ⟨es,m,n,x,y,rx,ry⟩ := PointEntry.paired h g space left right ta tb sp link l.ram l.board r.board l.initial r.initial
    exact ⟨es,x,y,m,n,.proof h rx,.proof g ry⟩
  | cell =>
    have count := (one.second.trans a.args.2.1).trans (two.second.trans d.args.2.1).symm
    obtain ⟨es,x,y,m,n,rx,ry⟩ := ParseEntry.paired h g space left right ta tb l r sp count link
    exact ⟨_,x,y,m,n,.cell h rx,.cell g ry⟩

#print axioms paired
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
