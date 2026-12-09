import Proofs.BlsFpNeg.RISCV64StandardResult

namespace Crypto.BlsFpNeg.RISCV64.Standard
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)

def entryMoves : List Op :=
  [scalar (.add 31 0 10) 2, scalar (.add 10 0 11) 2, scalar (.add 11 0 31) 2]

theorem prefix_decodes :
    (Crypto.BlsFpNeg.StandardImage.riscvInstructions.take 3).mapM decodeChunk = some entryMoves := by
  decide +kernel

theorem prefix_effect (s : CPU) :
    let out := execute entryMoves s
    out.reg 10#5 = s.reg 11#5 ∧ out.reg 11#5 = s.reg 10#5 ∧
    out.reg 1#5 = s.reg 1#5 ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.mem = s.mem ∧ out.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [entryMoves, execute, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  rfl

#print axioms prefix_effect
end Crypto.BlsFpNeg.RISCV64.Standard
