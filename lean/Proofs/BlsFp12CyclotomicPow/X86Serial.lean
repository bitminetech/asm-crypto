import Proofs.BlsFp12CyclotomicPow.X86BeginRounds
import Proofs.BlsFp12CyclotomicPow.X86ZeroReplay

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (Event byteView savedReg platformState)
open Crypto.BlsFp12Mul (values fromFp12)

structure NativeResult {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : values (byteView out.mem) (resultRegion call.cpu).base =
    reference (BlsFp12Mul.element (byteView call.cpu.mem) (baseRegion call.cpu).base) (exponent call.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = call.cpu.mem.readSize .q (link call.cpu).base
  live : out.ms = none
  stackPointer : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  frame : ∀ p, ¬(stack call.cpu).Contains p → ¬(resultRegion call.cpu).Contains p →
    out.mem.read p = call.cpu.mem.read p

end Crypto.BlsFp12CyclotomicPow.X86_64
