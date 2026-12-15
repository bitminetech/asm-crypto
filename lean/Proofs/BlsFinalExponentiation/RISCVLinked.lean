import Proofs.BlsFinalExponentiation.RISCVCode
import Proofs.BlsFp12Inverse.RISCVEqual
import Proofs.BlsFp12Conjugate.RISCVEqual
import Proofs.BlsFp12MulStandard.RISCVEqual
import Proofs.BlsFp12Frobenius.RISCVEqual
import Proofs.BlsFp12CyclotomicPow.RISCVEqual
import Proofs.RISCV64.Generated.SailBlsFinalExponentiationDecode

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr CPU)

inductive Image where
  | wrapper
  | inverse (i : BlsFp12Inverse.RISCV64.Image)
  | conjugate (i : BlsFp12Conjugate.RISCV64.Image)
  | multiply (i : BlsFp12MulStandard.RISCV64.Image)
  | frobenius (i : BlsFp12Frobenius.RISCV64.Image)
  | power (i : BlsFp12CyclotomicPow.RISCV64.Image)

def inverseAnchor (s : CPU) : CPU := { s with pc := s.pc + BitVec.ofInt 64 riscvInverseDelta }
def conjugateAnchor (s : CPU) : CPU := { s with pc := s.pc + BitVec.ofInt 64 riscvConjugateDelta }
def multiplyAnchor (s : CPU) : CPU := { s with pc := s.pc + BitVec.ofInt 64 riscvMultiplyDelta }
def frobeniusAnchor (s : CPU) : CPU := { s with pc := s.pc + BitVec.ofInt 64 riscvFrobeniusDelta }
def powerAnchor (s : CPU) : CPU := { s with pc := s.pc + BitVec.ofInt 64 riscvPowerDelta }

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .inverse i => i.bytes
  | .conjugate i => i.bytes
  | .multiply i => i.bytes
  | .frobenius i => i.bytes
  | .power i => i.bytes

def Image.address (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .inverse i => i.address (inverseAnchor s)
  | .conjugate i => i.addr (conjugateAnchor s)
  | .multiply i => i.address (multiplyAnchor s)
  | .frobenius i => i.base (frobeniusAnchor s).pc
  | .power i => i.address (powerAnchor s)

def text (s : CPU) (i : Image) : Region := ⟨i.address s, byteLength i.bytes + 2⟩

end Crypto.BlsFinalExponentiation.RISCV64
