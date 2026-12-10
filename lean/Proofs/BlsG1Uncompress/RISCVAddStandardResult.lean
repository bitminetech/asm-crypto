import Proofs.BlsG1Uncompress.RISCVAddStandardReplay
import Proofs.BlsG1Uncompress.RISCVCubeReference

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpAdd.RISCV64.Standard
open Crypto.BlsFpAdd (addResidues)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (writeWords nthWord)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open EthLib.Base.ByteOrder (ofLE toLE)

attribute [local irreducible] runDecoded fullCode readLimbs writeWords addResidues

theorem standard_add_words {base : Addr} {s : CPU} (h : StandardAddActual base s) :
    readLimbs (runDecoded fullCode s).mem (s.reg 12#5) =
      addResidues (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5)) := by
  have memory := (standard_add_replay h).2.1
  have word (i : Fin 6) :
      (runDecoded fullCode s).mem.read64 (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (addResidues (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5))) i.val := by
    rw [memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  have e := word 4
  have f := word 5
  generalize hw : addResidues (readLimbs s.mem (s.reg 10#5)) (readLimbs s.mem (s.reg 11#5)) = answer at *
  cases answer
  simp [readLimbs, nthWord] at a b c d e f ⊢
  exact ⟨a, b, c, d, e, f⟩

theorem standard_add_value {base : Addr} {s : CPU} (h : StandardAddActual base s) :
    (readLimbs (runDecoded fullCode s).mem (s.reg 12#5)).value =
      Crypto.BlsFpAdd.ethlibReference (readLimbs s.mem (s.reg 10#5)).bytes (readLimbs s.mem (s.reg 11#5)).bytes := by
  rw [standard_add_words h]
  exact Crypto.BlsFpAdd.residues_ethlib _ _ h.leftBound h.rightBound

end Crypto.BlsG1Uncompress.RISCV64
