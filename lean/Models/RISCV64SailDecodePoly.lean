import Models.RISCV64SailDecodeChaCha
import Proofs.Poly1305.RISCV64Code

namespace Crypto.RISCV64.SailPort

open LeanRV64D

def polyInstruction (decoded : Nat × instruction) : Option Crypto.Poly1305.RISCV64.Op := do
  match decoded.2 with
  | .Make_instruction_M (.MUL (r, l, d, ⟨.Low, .Signed, .Signed⟩)) => return .mul false (index d) (index l) (index r)
  | .Make_instruction_M (.MUL (r, l, d, ⟨.High, .Unsigned, .Unsigned⟩)) => return .mul true (index d) (index l) (index r)
  | .Make_instruction_R (.RTYPE (r, l, d, .SLTU)) => return .sltu (index d) (index l) (index r)
  | _ => return .core (← chachaInstruction decoded)

end Crypto.RISCV64.SailPort
