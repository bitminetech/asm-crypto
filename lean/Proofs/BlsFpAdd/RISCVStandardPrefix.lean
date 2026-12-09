import Proofs.BlsFpAdd.RISCVStandardCode
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.BlsFpAdd.RISCV64.Standard

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.AES128CTR.RISCV64 (runDecoded decodeChunk)

def entryMoves : List FpOp :=
  ([scalar (.add 31 0 10) 2, scalar (.add 10 0 12) 2,
    scalar (.add 12 0 11) 2, scalar (.add 11 0 31) 2] : List Crypto.Poly1305.RISCV64.Op).map .core

theorem prefix_decodes :
    (Crypto.BlsFpAdd.StandardImage.riscvInstructions.take 4).mapM decodeChunk = some entryMoves := by
  decide +kernel

theorem prefix_effect (s : CPU) :
    let out := runDecoded entryMoves s
    out.reg 10#5 = s.reg 12#5 ∧ out.reg 11#5 = s.reg 10#5 ∧
    out.reg 12#5 = s.reg 11#5 ∧ out.reg 1#5 = s.reg 1#5 ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [entryMoves, runDecoded, Crypto.AES128CTR.RISCV64.Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

  rfl

#print axioms prefix_effect
end Crypto.BlsFpAdd.RISCV64.Standard
