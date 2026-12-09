import Proofs.BlsFpAdd.RISCVStandardPrefix
import Proofs.BlsFpAdd.RISCVStandardSerial

namespace Crypto.BlsFpAdd.RISCV64.Standard

open Crypto.RISCV64 (CPU)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded)

def fullCode := entryMoves ++ code

theorem full_decoded_exact :
    Crypto.BlsFpAdd.StandardImage.riscvInstructions.mapM
      Crypto.AES128CTR.RISCV64.decodeChunk = some fullCode := by decide +kernel

attribute [local irreducible] runDecoded code entryMoves readLimbs writeWords addResidues

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem entry_serial (s : CPU)
    (constant : readLimbs s.mem (s.pc + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset) = modulusWords)
    (left : (readLimbs s.mem (s.reg 10#5)).value < modulus)
    (right : (readLimbs s.mem (s.reg 11#5)).value < modulus) :
    let a := readLimbs s.mem (s.reg 10#5)
    let b := readLimbs s.mem (s.reg 11#5)
    let out := runDecoded fullCode s
    out.mem = writeWords s.mem (s.reg 12#5) (addResidues a b) ∧
    out.pc = s.reg 1#5 &&& 18446744073709551614#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.reg 10#5 = 0#64 := by
  obtain ⟨dst, a, b, link, stack, mem, pc⟩ := prefix_effect s
  have pool : readLimbs (runDecoded entryMoves s).mem (constantAddr (runDecoded entryMoves s).pc) = modulusWords := by
    rw [mem, pc]
    simpa [constantAddr, riscvModulusOffset, Crypto.BlsFpAdd.StandardImage.riscvModulusOffset,
      BitVec.add_assoc] using constant
  have validA : (readLimbs (runDecoded entryMoves s).mem ((runDecoded entryMoves s).reg 11#5)).value < modulus := by
    rw [mem, a]; exact left
  have validB : (readLimbs (runDecoded entryMoves s).mem ((runDecoded entryMoves s).reg 12#5)).value < modulus := by
    rw [mem, b]; exact right
  have core := serial (runDecoded entryMoves s) pool validA validB
  dsimp only at core ⊢
  rw [mem, a, b, dst, link, stack] at core
  unfold fullCode
  rw [Crypto.AES128CTR.RISCV64.run_append]
  exact core

#print axioms entry_serial
end Crypto.BlsFpAdd.RISCV64.Standard
