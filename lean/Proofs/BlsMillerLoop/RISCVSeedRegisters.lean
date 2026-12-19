import Proofs.BlsMillerLoop.RISCVSites
import Proofs.BlsFp12CyclotomicPow.RISCVSeedReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (loop copyCycle zeroCycle copy_loop_reg zero_loop_reg)

theorem copy_keep (s : CPU) (n : Nat) : (loop copyCycle n s).reg 2 = s.reg 2 ∧
    Carried s (loop copyCycle n s) :=
  ⟨copy_loop_reg s 2 n (by decide) (by decide) (by decide) (by decide),⟨
    copy_loop_reg s 9 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 20 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 23 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 18 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 19 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 21 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 22 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 24 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 25 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 3 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 4 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 8 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 26 n (by decide) (by decide) (by decide) (by decide),
    copy_loop_reg s 27 n (by decide) (by decide) (by decide) (by decide)⟩⟩

theorem zero_keep (s : CPU) (n : Nat) : (loop zeroCycle n s).reg 2 = s.reg 2 ∧
    Carried s (loop zeroCycle n s) :=
  ⟨zero_loop_reg s 2 n (by decide) (by decide),⟨
    zero_loop_reg s 9 n (by decide) (by decide),
    zero_loop_reg s 20 n (by decide) (by decide),
    zero_loop_reg s 23 n (by decide) (by decide),
    zero_loop_reg s 18 n (by decide) (by decide),
    zero_loop_reg s 19 n (by decide) (by decide),
    zero_loop_reg s 21 n (by decide) (by decide),
    zero_loop_reg s 22 n (by decide) (by decide),
    zero_loop_reg s 24 n (by decide) (by decide),
    zero_loop_reg s 25 n (by decide) (by decide),
    zero_loop_reg s 3 n (by decide) (by decide),
    zero_loop_reg s 4 n (by decide) (by decide),
    zero_loop_reg s 8 n (by decide) (by decide),
    zero_loop_reg s 26 n (by decide) (by decide),
    zero_loop_reg s 27 n (by decide) (by decide)⟩⟩

#print axioms copy_keep
#print axioms zero_keep

end Crypto.BlsMillerLoop.RISCV64
