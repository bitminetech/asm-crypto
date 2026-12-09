import Proofs.BlsFpNeg.RISCV64StandardActual
import Proofs.AES128CTR.RISCV64Fragments

namespace Crypto.BlsFpNeg.RISCV64.Standard.Actual
open Crypto.BlsFpNeg
open Crypto.BlsFpNeg.RISCV64.Standard (entryMoves riscvModulusOffset)
open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core)
open Crypto.Poly1305.RISCV64 (execute)

def genericCode : List Crypto.AES128CTR.RISCV64.Op := fullCode.map .core

theorem generic_decoded_exact :
    Crypto.BlsFpNeg.StandardImage.riscvInstructions.mapM Crypto.AES128CTR.RISCV64.decodeChunk = some genericCode := by
  decide +kernel

theorem generic_effect (s : CPU) : runDecoded genericCode s = execute fullCode s := by
  exact run_core fullCode s

#print axioms generic_decoded_exact
end Crypto.BlsFpNeg.RISCV64.Standard.Actual
