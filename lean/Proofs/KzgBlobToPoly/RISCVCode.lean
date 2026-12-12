import Models.KzgBlobToPolyImage
import Proofs.X25519Add.RISCV64Frames
import Proofs.Poly1305.RISCV64Fragments

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.Poly1305.RISCV64 (Op decodeChunk checkFragment)
open Crypto.X25519.Add.RISCV64 (scalar)

def parserBase (base : Addr) := base + BitVec.ofInt 64 riscvParserDelta

def move (destination source : Reg) : Op := scalar (.add destination 0 source) 2

def saved : List Reg := [1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def storeSlots : List Op := saved.zipIdx.map fun (r, i) =>
  scalar (.store .double r 2 (BitVec.ofNat 64 (8 * i))) 2

def countLoad : Op := scalar (.load .double 9 11 0) 2

def enter : List Op :=
  [scalar (.addi 2 2 (-112#64)) 2] ++ storeSlots ++
  [move 19 12, move 18 10, countLoad, scalar (.addi 20 0 0) 2]

def testIndex : List Op := [scalar (.branch .geu 20 9 24) 4]

def operands : List Op :=
  [scalar (.slli 11 20 5) 4, scalar (.add 10 18 11) 4, scalar (.add 11 11 19) 2]

def call : Op := .core (.core (.jal 1 (BitVec.ofInt 64 (riscvParserDelta - riscvParserCall))))

def testStatus : Op := scalar (.branch .ne 10 0 8) 2

def increment : List Op := [scalar (.addi 20 20 1) 2, scalar (.jump (-22#64)) 2]

def success : Op := scalar (.addi 10 0 0) 2

def loadSlots : List Op := saved.zipIdx.map fun (r, i) =>
  scalar (.load .double r 2 (BitVec.ofNat 64 (8 * i))) 2

def leave : List Op := loadSlots ++ [scalar (.addi 2 2 112) 2, scalar .ret 2]

def code : List Op :=
  enter ++ testIndex ++ operands ++ [call, testStatus] ++ increment ++ [success] ++ leave

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

theorem fragments_checked :
    checkFragment riscvInstructions 0 enter = true ∧
    checkFragment riscvInstructions 0x24 testIndex = true ∧
    checkFragment riscvInstructions 0x28 (operands ++ [call]) = true ∧
    checkFragment riscvInstructions 0x36 [testStatus] = true ∧
    checkFragment riscvInstructions 0x38 increment = true ∧
    checkFragment riscvInstructions 0x3c [success] = true ∧
    checkFragment riscvInstructions 0x3e leave = true := by decide +kernel

end Crypto.Kzg.BlobToPoly.RISCV64
