import Models.X25519CswapImage
import Proofs.Poly1305.ARM64Scheduling
import Proofs.Keccak256.ARM64Code

namespace Crypto.X25519Cswap.ARM64

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine localInstruction)

def xorRegister (dst x y : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .EOR dst x y .LSL 0

def maskRegister (dst : Arm64.Reg) : Arm64.Instr :=
  .logicalShift .W64 .AND dst dst .x2 .LSL 0

def swapPair (offset : BitVec 64) : List Arm64.Instr :=
  [.ldp .W64 false .x3 .x4 (.Offset .x0 offset), .ldp .W64 false .x5 .x6 (.Offset .x1 offset),
    xorRegister .x7 .x3 .x5, xorRegister .x8 .x4 .x6, maskRegister .x7, maskRegister .x8,
    xorRegister .x3 .x3 .x7, xorRegister .x4 .x4 .x8, xorRegister .x5 .x5 .x7, xorRegister .x6 .x6 .x8,
    .stp .W64 .x3 .x4 (.Offset .x0 offset), .stp .W64 .x5 .x6 (.Offset .x1 offset)]

def returnCode : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def code : List Arm64.Instr := swapPair 0 ++ swapPair 16 ++ returnCode

abbrev image := routineImage instructions

theorem image_decodes : instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

theorem image_checked : checkStraightLine image 0 code = true := by
  decide +kernel

end Crypto.X25519Cswap.ARM64
