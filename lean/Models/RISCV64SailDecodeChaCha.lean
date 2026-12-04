import Models.RISCV64SailDecodeChunks
import Proofs.ChaCha20.RISCV64Code

namespace Crypto.RISCV64.SailPort

open LeanRV64D

/-- Project an ADDIW and its compressed equivalent onto the existing 32-bit
arithmetic instruction vocabulary. -/
def chachaInstruction (decoded : Nat × instruction) : Option Crypto.ChaCha20.RISCV64.Op := do
  let (width, ast) := decoded
  let scalarInst := match expanded ast with
    | some (.ExecuteAs i) => i
    | _ => ast
  match scalarInst with
  | .Make_instruction_A (.ADDIW (imm, r, d)) => return .addImmediateWord (index d) (index r) (imm.signExtend 32) width
  | _ => return .core (← hmacInstruction decoded)

end Crypto.RISCV64.SailPort
