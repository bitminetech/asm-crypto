import Models.RISCV64SailDecodePoly
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.RISCV64.SailPort

open LeanRV64D

def aesInstruction (decoded : Nat × instruction) : Option Crypto.AES128CTR.RISCV64.Op := do
  match decoded.2 with
  | .Make_instruction_L (.LOAD (off, r, d, true, 4)) => return .loadUnsignedWord (index d) (index r) (off.signExtend 64)
  | .Make_instruction_I (.ITYPE (1#12, r, d, .SLTIU)) => return .setIfZero (index d) (index r)
  | .Make_instruction_I (.ITYPE (imm, r, d, .XORI)) => return .xorImmediate (index d) (index r) (imm.signExtend 64)
  | .Make_instruction_B (.BTYPE (off, .Regidx 0#5, r, .BGE)) => return .branchNonnegative (index r) (off.signExtend 64)
  | _ => return .core (← polyInstruction decoded)

end Crypto.RISCV64.SailPort
