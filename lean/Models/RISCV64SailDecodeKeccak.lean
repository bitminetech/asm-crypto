import Models.RISCV64SailDecodeChunks
import Proofs.Keccak256.RISCV64Code

namespace Crypto.RISCV64.SailPort

open LeanRV64D

def keccakInstruction (decoded : Nat × instruction) : Option Crypto.Keccak256.RISCV64.Op := do
  match decoded.2 with
  | .ITYPE (imm, r, d, .XORI) => return .xorImmediate (index d) (index r) (imm.signExtend 64)
  | .RTYPE (r, l, d, .SUB) => return .core (.sub (index d) (index l) (index r))
  | _ => return .core (.scalar (← shaInstruction decoded))

end Crypto.RISCV64.SailPort
