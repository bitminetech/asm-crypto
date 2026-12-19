import Proofs.BlsPairingCheck.RISCVCode
import Proofs.BlsG1Affine.RISCVLinked
import Proofs.BlsG2Affine.RISCVLinked
import Proofs.BlsMillerLoop.RISCVLinked
import Proofs.BlsFp12Conjugate.RISCVLinked
import Proofs.BlsFp12MulStandard.RISCVLinked
import Proofs.BlsFinalExponentiation.RISCVLinked

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsPairingCheck.Image

open Crypto.RISCV64 (CPU)

def g1Base (base : Word) := base + BitVec.ofInt 64 riscvG1AffineDelta
def g2Base (base : Word) := base + BitVec.ofInt 64 riscvG2AffineDelta
def millerBase (base : Word) := base + BitVec.ofInt 64 riscvMillerDelta
def conjBase (base : Word) := base + BitVec.ofInt 64 riscvConjugateDelta
def mulBase (base : Word) := base + BitVec.ofInt 64 riscvMultiplyDelta
def finalBase (base : Word) := base + BitVec.ofInt 64 riscvFinalDelta
def oneBase (base : Word) := base + BitVec.ofInt 64 riscvOneDelta

inductive Piece where
  | wrapper
  | g1 (image : BlsG1Affine.RISCV64.Image)
  | g2 (image : BlsG2Affine.RISCV64.Image)
  | miller (image : BlsMillerLoop.RISCV64.Piece)
  | conj (image : BlsFp12Conjugate.RISCV64.Image)
  | mul (image : BlsFp12MulStandard.RISCV64.Image)
  | final (image : BlsFinalExponentiation.RISCV64.Image)

def anchor (s : CPU) (base : Word) : CPU := {s with pc := base}

def Piece.bytes : Piece → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .g1 i => i.bytes
  | .g2 i => i.bytes
  | .miller i => i.bytes
  | .conj i => i.bytes
  | .mul i => i.bytes
  | .final i => i.bytes

def Piece.addr (s : CPU) : Piece → Word
  | .wrapper => s.pc
  | .g1 i => i.address (anchor s (g1Base s.pc))
  | .g2 i => i.address (anchor s (g2Base s.pc))
  | .miller i => i.addr (anchor s (millerBase s.pc))
  | .conj i => i.addr (anchor s (conjBase s.pc))
  | .mul i => i.address (anchor s (mulBase s.pc))
  | .final i => i.address (anchor s (finalBase s.pc))

def Piece.region (s : CPU) (i : Piece) : Region :=
  ⟨i.addr s,Keccak256.byteLength i.bytes + 2⟩

theorem wrapper_address (s : CPU) : Piece.wrapper.addr s = s.pc := rfl

#print axioms wrapper_address

end Crypto.BlsPairingCheck.RISCV64
