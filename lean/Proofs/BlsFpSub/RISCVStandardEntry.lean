import Proofs.BlsFpSub.RISCVStandardPrefix
import Proofs.BlsFpSub.RISCVStandardSerial

namespace Crypto.BlsFpSub.RISCV64.Standard

open Crypto.RISCV64 (CPU)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded)

def fullCode := entryMoves ++ code

theorem full_decoded_exact :
    Crypto.BlsFpSub.StandardImage.riscvInstructions.mapM
      Crypto.AES128CTR.RISCV64.decodeChunk = some fullCode := by decide +kernel

attribute [local irreducible] runDecoded code entryMoves readLimbs writeWords subtractResidues

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem entry_serial (s : CPU)
    (constant : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords)
    :
    let a := readLimbs s.mem (s.reg 10#5)
    let b := readLimbs s.mem (s.reg 11#5)
    let out := runDecoded fullCode s
    out.mem = writeWords s.mem (s.reg 12#5) (subtractResidues a b) ∧
    out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.reg 10#5 = 0#64 := by
  obtain ⟨dst, a, b, link, stack, mem, pc⟩ := prefix_effect s
  have pool : readLimbs (runDecoded entryMoves s).mem (constantAddr (runDecoded entryMoves s).pc) = modulusWords := by
    rw [mem, pc]
    simpa [constantAddr, riscvModulusOffset, Crypto.BlsFpSub.StandardImage.riscvModulusOffset,
      BitVec.add_assoc] using constant
  have core := serial (runDecoded entryMoves s) pool
  dsimp only at core ⊢
  rw [mem, a, b, dst, link, stack] at core
  unfold fullCode
  rw [Crypto.AES128CTR.RISCV64.run_append]
  exact core

#print axioms entry_serial
end Crypto.BlsFpSub.RISCV64.Standard
