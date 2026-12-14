import Proofs.BlsFp12CyclotomicPow.RISCVContext
set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access Instruction reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_recover values_canonical)
open EthLib.Cryptography.Bls (Fp12)

def baseValue (s : CPU) : Fp12 := toFp12 (element s.mem (baseRegion s).base)

structure Running (start now : CPU) : Prop where
  context : Context start now
  pointers : Pointers start now

end Crypto.BlsFp12CyclotomicPow.RISCV64
