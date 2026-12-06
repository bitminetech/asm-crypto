import Reference.KzgCellChallenge
import Proofs.ARM64.ImportedPaddingFinish
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Kzg.CellChallenge

open Crypto.ARM64.Imported (rev64_byte write64_byte)
open EthLib.Base.ByteOrder (toBE getElem_toBE)

theorem word_big_endian (word : BitVec 64) (i : Fin 8) :
    (Arm64.rev64 word).extractLsb' (8 * i.val) 8 = ((toBE 8 word.toNat)[i.val]'i.isLt).toBitVec := by
  rw [rev64_byte, getElem_toBE i.isLt]
  apply BitVec.toNat_inj.mp
  have step : 256 ^ (7 - i.val) = 2 ^ (8 * (7 - i.val)) := by
    rw [Nat.pow_mul]
  rw [step]
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, UInt8.toNat_toBitVec, UInt8.toNat_ofNat]

theorem write_big_endian (mem : Arm64.Memory) (base word : BitVec 64) (i : Fin 8) :
    (mem.write64 base (Arm64.rev64 word)).read8 (base + BitVec.ofNat 64 i.val) =
      ((toBE 8 word.toNat)[i.val]'i.isLt).toBitVec := by
  rw [write64_byte, word_big_endian]

end Crypto.Kzg.CellChallenge
