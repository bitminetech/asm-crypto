import Models.SHA512BlocksImage
import Proofs.Poly1305.ARM64Replay
import Models.X86SHA256Decode
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.SHA512Blocks

namespace ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def countLoad : Arm64.Instr := .ldr .W64 .X64 false .x2 (.Offset .x2 0)
def statusWrite : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0#16 0

theorem countLoad_bound :
    checkStraightLine (routineImage Image.ARM64) 4 [countLoad] = true := by decide +kernel

theorem statusWrite_bound :
    checkStraightLine (routineImage Image.ARM64) 920 [statusWrite] = true := by decide +kernel

end ARM64

namespace X86_64

open X86

def countLoad : Instr := ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩
def statusWrite : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

theorem countLoad_bound :
    Crypto.X86_64.decodeAt (Image.X86_64.flatMap Array.toList).toArray 17 = some countLoad := by decide +kernel

theorem statusWrite_bound :
    Crypto.X86_64.decodeAt (Image.X86_64.flatMap Array.toList).toArray 1115 = some statusWrite := by decide +kernel

end X86_64

namespace RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)

def countLoad : Op := .core (.core (.scalar ⟨.load .double 12 12 0, 2⟩))
def statusWrite : Op := .core (.core (.scalar ⟨.addi 10 0 0, 2⟩))

theorem countLoad_bound :
    decodeChunk Image.RISCV64[14]! = some countLoad := by decide +kernel

theorem statusWrite_bound :
    decodeChunk Image.RISCV64[420]! = some statusWrite := by decide +kernel

end RISCV64

end Crypto.SHA512Blocks
