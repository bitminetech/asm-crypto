import Proofs.BlsMillerLoop.X86Effects
import Proofs.BlsMillerLoop.X86Image
import Proofs.BlsFp12CyclotomicPow.X86Family

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

scoped instance : BlsFp12Square.X86_64.FeatureProfile := ⟨hasADX⟩
scoped instance : BlsFp12MulLineStandard.X86_64.FeatureProfile := ⟨hasADX⟩

local instance : BlsFp12CyclotomicPow.X86_64.FeatureProfile := ⟨hasADX⟩

def wrapper (base : Word) : Family Unit :=
  { BlsFp12CyclotomicPow.X86_64.wrapperFamily base with
    bytes := fun _ => bytes hasADX
    decoder := fun _ => decodeChunk }

def lineBase (base : Word) := base + BitVec.ofInt 64 x86MulLineDelta
def squareBase (base : Word) := base + BitVec.ofInt 64 x86SquareDelta
def stepBase (add : Bool) (base : Word) :=
  base + BitVec.ofInt 64 (if add then x86AddDelta else x86DoubleDelta)

inductive Piece where
  | wrapper
  | line (image : BlsFp12MulLineStandard.X86_64.Image)
  | square (image : BlsFp12Square.X86_64.Image)
  | point (add : Bool) (image : BlsMiller.X86_64.Image add)

def anchor (s : Cpu) (base : Word) : Cpu := {s with rip := base}

def Piece.bytes (s : Cpu) : Piece → List (Array UInt8)
  | .wrapper => X86_64.bytes hasADX
  | .line i => i.bytes
  | .square i => i.bytes
  | .point add i => i.bytes (anchor s (stepBase add s.rip))

def Piece.addr (s : Cpu) : Piece → Word
  | .wrapper => s.rip
  | .line i => i.address (anchor s (lineBase s.rip))
  | .square i => i.address (anchor s (squareBase s.rip))
  | .point add i => i.addr (anchor s (stepBase add s.rip))

def Piece.region (s : Cpu) (i : Piece) : Region :=
  ⟨i.addr s,Keccak256.byteLength (i.bytes s)⟩

theorem wrapper_address (s : Cpu) : Piece.wrapper.addr s = s.rip := rfl

theorem wrapper_bytes (s : Cpu) : Piece.wrapper.bytes s = (wrapper s.rip).bytes () := rfl

theorem profile_match :
    BlsFp12Square.X86_64.hasADX = hasADX ∧
      BlsFp12MulLineStandard.X86_64.hasADX = hasADX :=
  ⟨rfl,rfl⟩

#print axioms wrapper_address
#print axioms wrapper_bytes
#print axioms profile_match

end Crypto.BlsMillerLoop.X86_64
