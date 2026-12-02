import Proofs.AES128CTR.Cipher
import Proofs.AES128CTR.KeySchedule
import Proofs.ChaCha20.KernelBV

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Key aes128Expand)
open EthLib.Cryptography.Aes (roundKey)

def roundWords (expanded : Array (BitVec 32)) (round : Fin 11) : Words := fun group =>
  let first := 4 * round.val + 2 * (group.val % 2)
  expanded.getD (first + 1) 0 ++ expanded.getD first 0

def schedulePlanes (key : AES128Key) (round : Fin 11) : Planes 64 :=
  bitslice (roundWords (expandWords key) round)

theorem schedulePlanes_block (key : AES128Key) (round : Fin 11) (block : Fin 4) :
    blockInPlanes (schedulePlanes key round) block = roundKey (Nr := 10) (aes128Expand key) round.val (by omega) := by
  rw [schedulePlanes, blockInPlanes_bitslice]
  apply Vector.ext
  intro i hi
  let first := 4 * round.val
  let words := expandWords key
  have wordAt (j : Nat) (valid : j < 4) :
      (aes128Expand key)[first + j]'(by have := round.isLt; dsimp [first]; omega) =
        wordBytes (words.getD (first + j) 0) := by
    rw [← expandWords_ref, Vector.getElem_ofFn]
  have group : ((16 * block.val + i) / 8) % 2 = i / 8 := by omega
  have byte : (16 * block.val + i) % 8 = i % 8 := by omega
  simp only [blockInWords, roundWords, roundKey, Vector.getElem_ofFn]
  rw [group, byte, wordAt (i / 4) (by omega)]
  simp only [wordBytes, Vector.getElem_ofFn]
  apply UInt8.toBitVec_inj.mp
  change ((words.getD (first + 2 * (i / 8) + 1) 0) ++ (words.getD (first + 2 * (i / 8)) 0)).extractLsb'
    (8 * (i % 8)) 8 = (words.getD (first + i / 4) 0).extractLsb' (8 * (i % 4)) 8
  interval_cases i <;> simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] <;> bv_kernel

end Crypto.AES128CTR
