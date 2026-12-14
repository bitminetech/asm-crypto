import Proofs.BlsFp12CyclotomicPow.X86ChildDispatch

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_canonical values_recover)
open EthLib.Cryptography.Bls (Fp12)

def baseValue (s : Cpu) : Fp12 := toFp12 (element (byteView s.mem) (baseRegion s).base)

def powered (s : Cpu) (a : Fp12) : Prop :=
  values (byteView s.mem) (resultRegion s).base = fromFp12 a

structure Running (start now : Cpu) : Prop where
  context : Context start now
  live : now.ms = none
  pointers : Pointers start now

end Crypto.BlsFp12CyclotomicPow.X86_64
