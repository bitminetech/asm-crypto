import Proofs.BlsMillerLoop.RISCVEffects
import Proofs.BlsMillerLoop.RISCVImage

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image

open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

def lineBase (base : Word) := base + BitVec.ofInt 64 riscvMulLineDelta
def squareBase (base : Word) := base + BitVec.ofInt 64 riscvSquareDelta
def stepBase (add : Bool) (base : Word) :=
  base + BitVec.ofInt 64 (if add then riscvAddDelta else riscvDoubleDelta)

inductive Piece where
  | wrapper
  | line (image : BlsFp12MulLineStandard.RISCV64.Image)
  | square (image : BlsFp12Square.RISCV64.Image)
  | point (add : Bool) (image : BlsMiller.RISCV64.Image add)

def anchor (s : CPU) (base : Word) : CPU := {s with pc := base}

def Piece.bytes : Piece → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .line i => i.bytes
  | .square i => i.bytes
  | .point _ i => i.bytes

def Piece.addr (s : CPU) : Piece → Word
  | .wrapper => s.pc
  | .line i => i.address (anchor s (lineBase s.pc))
  | .square i => i.address (anchor s (squareBase s.pc))
  | .point add i => i.addr (anchor s (stepBase add s.pc))

def Piece.region (s : CPU) (i : Piece) : Region :=
  ⟨i.addr s,Keccak256.byteLength i.bytes + 2⟩

theorem wrapper_address (s : CPU) : Piece.wrapper.addr s = s.pc := rfl

theorem child_verified (i : Piece) (child : i ≠ .wrapper) : CheckedSailImage i.bytes := by
  cases i with
  | wrapper => contradiction
  | line i => exact BlsFp12MulLineStandard.RISCV64.Image.verified
  | square i => exact BlsFp12Square.RISCV64.Image.verified
  | point _ i => exact i.verified

#print axioms wrapper_address
#print axioms child_verified

end Crypto.BlsMillerLoop.RISCV64
