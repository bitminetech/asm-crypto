import Proofs.BlsG1Affine.CallSites
import Proofs.BlsFp6Mul.RISCVCode
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave scalar)
open Crypto.BlsFp6Mul.RISCV64 (address move)

def enter : List Op := (callerEnter 144).map Op.core ++ [move 9 11, move 18 10]

def leave : List Op :=
  .core (scalar (.addi 10 0 0) 2) :: (callerLeave 144).map Op.core

def baseRegister : Buffer → Reg
  | .input => 18
  | .temporary => 2
  | .output => 9

def arguments (site : Site) : List Op :=
  (List.zip [10, 11, 12] site.arguments).map fun (reg, operand) =>
    address reg (baseRegister operand.buffer) operand.offset

def call (site : Site) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.operation.riscvDelta - offset)))))

def code : List Op :=
  enter ++ ((calls.zip riscvCallOffsets).map fun (site, offset) =>
    arguments site ++ [call site offset]).flatten ++ leave

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG1Affine.RISCV64
