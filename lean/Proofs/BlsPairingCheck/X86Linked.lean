import Proofs.BlsPairingCheck.X86Code
import Proofs.BlsG1Affine.X86Linked
import Proofs.BlsG2Affine.X86Linked
import Proofs.BlsMillerLoop.X86Linked
import Proofs.BlsFp12Conjugate.X86Linked
import Proofs.BlsFp12MulStandard.X86Linked
import Proofs.BlsFinalExponentiation.X86Linked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsPairingCheck.Image

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

scoped instance : BlsG1Affine.X86_64.FeatureProfile := ⟨hasADX⟩
scoped instance : BlsG2Affine.X86_64.FeatureProfile := ⟨hasADX⟩
scoped instance : BlsFp12MulStandard.X86_64.FeatureProfile := ⟨hasADX⟩

def wrapper (base : Word) : Family Unit :=
  { BlsMillerLoop.X86_64.wrapper base with
    bytes := fun _ => bytes hasADX
    decoder := fun _ => decodeChunk }

def g1Base (base : Word) := base + BitVec.ofInt 64 x86G1AffineDelta
def g2Base (base : Word) := base + BitVec.ofInt 64 x86G2AffineDelta
def millerBase (base : Word) := base + BitVec.ofInt 64 x86MillerDelta
def conjBase (base : Word) := base + BitVec.ofInt 64 (conjDelta hasADX)
def mulBase (base : Word) := base + BitVec.ofInt 64 x86MultiplyDelta
def finalBase (base : Word) := base + BitVec.ofInt 64 x86FinalDelta
def oneBase (base : Word) := base + BitVec.ofInt 64 x86OneDelta

inductive Piece where
  | wrapper
  | g1 (image : BlsG1Affine.X86_64.Image)
  | g2 (image : BlsG2Affine.X86_64.Image)
  | miller (image : BlsMillerLoop.X86_64.Piece)
  | conj (image : BlsFp12Conjugate.X86_64.Image)
  | mul (image : BlsFp12MulStandard.X86_64.Image)
  | final (image : BlsFinalExponentiation.X86_64.Image)

def anchor (s : Cpu) (base : Word) : Cpu := {s with rip := base}

def Piece.bytes (s : Cpu) : Piece → List (Array UInt8)
  | .wrapper => X86_64.bytes hasADX
  | .g1 i => i.bytes
  | .g2 i => i.bytes
  | .miller i => i.bytes (anchor s (millerBase s.rip))
  | .conj i => i.bytes
  | .mul i => i.bytes
  | .final i => i.bytes

def Piece.addr (s : Cpu) : Piece → Word
  | .wrapper => s.rip
  | .g1 i => i.address (anchor s (g1Base s.rip))
  | .g2 i => i.address (anchor s (g2Base s.rip))
  | .miller i => i.addr (anchor s (millerBase s.rip))
  | .conj i => i.address (anchor s (conjBase s.rip))
  | .mul i => i.address (anchor s (mulBase s.rip))
  | .final i => i.address (anchor s (finalBase s.rip))

def Piece.region (s : Cpu) (i : Piece) : Region :=
  ⟨i.addr s,Keccak256.byteLength (i.bytes s)⟩

theorem wrapper_address (s : Cpu) : Piece.wrapper.addr s = s.rip := rfl

theorem wrapper_bytes (s : Cpu) : Piece.wrapper.bytes s = (wrapper s.rip).bytes () := rfl

theorem profile_match :
    BlsG1Affine.X86_64.accelerated = hasADX ∧ BlsG2Affine.X86_64.accelerated = hasADX ∧
    BlsFp12MulStandard.X86_64.hasADX = hasADX ∧ BlsFinalExponentiation.X86_64.hasADX = hasADX :=
  ⟨rfl,rfl,rfl,rfl⟩

#print axioms wrapper_address
#print axioms wrapper_bytes
#print axioms profile_match

end Crypto.BlsPairingCheck.X86_64
