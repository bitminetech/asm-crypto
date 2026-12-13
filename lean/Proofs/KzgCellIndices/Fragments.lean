import Proofs.KzgCellIndices.Decoded
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.X86Fragments
import Proofs.Poly1305.RISCV64Fragments
import Proofs.RISCV64.SailOperandProof

namespace Crypto.KzgCellIndices.ARM64

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)

abbrev image := routineImage instructions

theorem fragments_checked :
    checkStraightLine image 4 (code.take 1) = true ∧
    checkStraightLine image 8 ((code.drop 1).take 3) = true ∧
    checkStraightLine image 20 ((code.drop 4).take 2) = true ∧
    checkStraightLine image 28 ((code.drop 6).take 2) = true ∧
    checkStraightLine image 36 (code.drop 8) = true := by decide +kernel

end Crypto.KzgCellIndices.ARM64

namespace Crypto.KzgCellIndices.X86_64

open Crypto.Poly1305.X86_64 (checkFragment)

theorem fragments_checked :
    checkFragment instructions 3 (code.take 2) = true ∧
    checkFragment instructions 8 ((code.drop 2).take 2) = true ∧
    checkFragment instructions 17 ((code.drop 4).take 3) = true ∧
    checkFragment instructions 27 ((code.drop 7).take 2) = true ∧
    checkFragment instructions 33 (code.drop 9) = true := by decide +kernel

end Crypto.KzgCellIndices.X86_64

namespace Crypto.KzgCellIndices.RISCV64

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op checkFragment)
open Crypto.RISCV64.SailPort (validPoly)

def wrap (i : Instruction) : Op := .core (.core (.scalar i))

theorem wrapped_decode :
    instructions.tail.mapM Crypto.Poly1305.RISCV64.decodeChunk = some (code.map wrap) := by decide +kernel

theorem fragments_checked :
    let wrapped := code.map wrap
    checkFragment instructions 2 (wrapped.take 1) = true ∧
    checkFragment instructions 4 ((wrapped.drop 1).take 1) = true ∧
    checkFragment instructions 8 ((wrapped.drop 2).take 2) = true ∧
    checkFragment instructions 16 ((wrapped.drop 4).take 3) = true ∧
    checkFragment instructions 22 ((wrapped.drop 7).take 2) = true ∧
    checkFragment instructions 26 (wrapped.drop 9) = true := by decide +kernel

theorem validDecoded :
    (instructions.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true := by
  decide +kernel

end Crypto.KzgCellIndices.RISCV64
