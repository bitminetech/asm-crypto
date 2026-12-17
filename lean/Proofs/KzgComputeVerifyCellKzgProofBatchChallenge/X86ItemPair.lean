import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Invoked
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : Cpu} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {adx : Bool} {auth : Authority}

theorem paired {stk : Region}
    (space : Allocation b q stk fixed)
    (left right : Crypto.X86_64.Environment (ownership b stk fixed)) (ta tb : Nat)
    (level : s.regs.get .rsp = t.regs.get .rsp)
    (one : Launch s v u j.site.call base) (two : Launch t z w j.site.call base)
    (a : Pending base b q j i.val v) (d : Pending base b q j i.val z)
    (h : j.Admitted b q stk fixed base adx auth u i)
    (g : j.Admitted b q stk fixed base adx auth w i)
    : ∃ es x y, Invoked base adx auth space left ta u j i es x ∧
        Invoked base adx auth space right tb w j i es y := by
  have sp : u.regs.get .rsp = w.regs.get .rsp := by rw [one.frame.level,two.frame.level,level]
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
