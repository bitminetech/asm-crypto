import Proofs.BlsFinalExponentiation.X86Code
import Proofs.BlsFp12Inverse.X86Equal
import Proofs.BlsFp12Conjugate.X86Equal
import Proofs.BlsFp12MulStandard.X86Equal
import Proofs.BlsFp12Frobenius.X86Equal
import Proofs.BlsFp12CyclotomicPow.X86Equal

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.X86_64

open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)
open X86

abbrev FeatureProfile := BlsFp12MulStandard.X86_64.FeatureProfile
variable [FeatureProfile]
abbrev hasADX : Bool := BlsFp12MulStandard.X86_64.hasADX

instance inverseProfile : BlsFp12Inverse.X86_64.FeatureProfile := ⟨hasADX⟩
instance frobeniusProfile : BlsFp12Frobenius.X86_64.FeatureProfile := ⟨hasADX⟩

inductive Image where
  | wrapper
  | inverse (i : BlsFp12Inverse.X86_64.Image)
  | conjugate (i : BlsFp12Conjugate.X86_64.Image)
  | multiply (i : BlsFp12MulStandard.X86_64.Image)
  | frobenius (i : BlsFp12Frobenius.X86_64.Image)
  | power (i : BlsFp12CyclotomicPow.X86_64.Image)

def inverseAnchor (s : Cpu) : Cpu := { s with rip := s.rip + BitVec.ofInt 64 x86InverseDelta }
def conjugateAnchor (s : Cpu) : Cpu := { s with rip := s.rip + BitVec.ofInt 64 (if hasADX then x86ADXConjugateDelta else x86ConjugateDelta) }
def multiplyAnchor (s : Cpu) : Cpu := { s with rip := s.rip + BitVec.ofInt 64 x86MultiplyDelta }
def frobeniusAnchor (s : Cpu) : Cpu := { s with rip := s.rip + BitVec.ofInt 64 x86FrobeniusDelta }
def powerAnchor (s : Cpu) : Cpu := { s with rip := s.rip + BitVec.ofInt 64 x86PowerDelta }

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => instructions hasADX
  | .inverse i => i.bytes
  | .conjugate i => i.bytes
  | .multiply i => i.bytes
  | .frobenius i => i.bytes
  | .power i => i.bytes

def Image.address (s : Cpu) : Image → Val
  | .wrapper => s.rip
  | .inverse i => i.address (inverseAnchor s)
  | .conjugate i => i.address (conjugateAnchor s)
  | .multiply i => i.address (multiplyAnchor s)
  | .frobenius i => i.base (frobeniusAnchor s).rip
  | .power i => i.address (powerAnchor s)

def text (s : Cpu) (i : Image) : Region := ⟨i.address s, byteLength i.bytes⟩

end Crypto.BlsFinalExponentiation.X86_64
