import Proofs.BlsFp12CyclotomicPow.RISCVBeginRounds
import Proofs.BlsFp12CyclotomicPow.RISCVZeroSeed
import Proofs.BlsFp12CyclotomicPow.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Mul (values element fromFp12)

structure NativeResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : values out.mem (resultRegion c.cpu).base =
    reference (element c.cpu.mem (baseRegion c.cpu).base) (exponent c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

end Crypto.BlsFp12CyclotomicPow.RISCV64
