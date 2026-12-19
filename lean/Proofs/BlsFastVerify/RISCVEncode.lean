import Proofs.BlsFastVerify.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

theorem ToEncode.same (h : ToEncode l msg base a s t)
    (j : ToEncode l msg base b u w) (sp : stack a = stack b) : BlsG1Compress.RISCV64.SamePublic t w := by
  have x := h.sent.landed
  have y := j.sent.landed
  rw [← sp] at y
  obtain ⟨i,o⟩ := x.actual
  obtain ⟨i',o'⟩ := y.actual
  exact ⟨x.sp.trans y.sp.symm,i.trans i'.symm,o.trans o'.symm,x.link.trans y.link.symm⟩

#print axioms ToEncode.same

end Crypto.BlsFastVerify.RISCV64.Stages
