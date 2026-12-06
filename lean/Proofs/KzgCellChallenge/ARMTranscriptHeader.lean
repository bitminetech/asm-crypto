import Proofs.KzgCellChallenge.ARMDomain
import Proofs.KzgCellChallenge.Endian
import Proofs.KzgCellChallenge.WorkspaceEncoding
import Mathlib.Tactic.IntervalCases

namespace Crypto.Kzg.CellChallenge.ARM64

open Crypto.Baseline (Address)
open Crypto.HMACSHA256 (appended_bytes)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open EthLib.Cryptography.Kzg.Constants
open EthLib.Base.ByteOrder (toBE)

private def fixedHeader : ByteArray :=
  RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN ++ eight FIELD_ELEMENTS_PER_BLOB ++ eight FIELD_ELEMENTS_PER_CELL

private theorem fixed_size : fixedHeader.size = 32 := by decide +kernel

private theorem eight_size (x : Nat) : (eight x).size = 8 := by simp [eight, ByteArray.size]

private theorem fixed_byte (m n : BitVec 64) (i : Fin 32) :
    (prefixWord m n (i.val / 8)).extractLsb' (8 * (i.val % 8)) 8 = fixedHeader[i.val]!.toBitVec := by
  have stored : ∀ j : Fin 32,
      (prefixWord 0 0 (j.val / 8)).extractLsb' (8 * (j.val % 8)) 8 = fixedHeader[j.val]!.toBitVec := by
    decide +kernel
  have index : i.val / 8 < 4 := by have := i.isLt; omega
  have word : prefixWord m n (i.val / 8) = prefixWord 0 0 (i.val / 8) := by
    generalize i.val / 8 = k at index ⊢
    interval_cases k <;> rfl
  rw [word]
  exact stored i

theorem prefix_written (mem : Arm64.Memory) (base m n : BitVec 64) :
    ByteSpan (writeWords mem base (prefixWord m n) 6) base (header m.toNat n.toNat) := by
  let out := writeWords mem base (prefixWord m n) 6
  have fixedAt : ByteSpan out base fixedHeader := by
    intro i
    have fits : i.val < 32 := fixed_size ▸ i.isLt
    let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have word := writeWords_byte mem base (prefixWord m n) 6 (i.val / 8) j (by omega) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (i.val / 8) + j.val = i.val by dsimp [j]; omega] at word
    exact word.trans (fixed_byte m n ⟨i.val, fits⟩)
  have indicesAt (k : Nat) (word : BitVec 64) (index : k < 6)
      (eq : prefixWord m n k = Arm64.rev64 word) :
      ByteSpan out (base + BitVec.ofNat 64 (8 * k)) (eight word.toNat) := by
    intro i
    have small : i.val < 8 := eight_size _ ▸ i.isLt
    have byte := writeWords_byte mem base (prefixWord m n) 6 k ⟨i.val, small⟩ index (by decide)
    rw [eq, word_big_endian word ⟨i.val, small⟩] at byte
    rw [getElem!_pos (eight word.toNat) i.val i.isLt]
    exact byte
  have atM := indicesAt 4 m (by decide) rfl
  have mWord : ByteSpan out (base + BitVec.ofNat 64 fixedHeader.size) (eight m.toNat) := by
    rw [fixed_size]
    exact atM
  have atN := indicesAt 5 n (by decide) rfl
  have nWord : ByteSpan out (base + BitVec.ofNat 64 (fixedHeader ++ eight m.toNat).size) (eight n.toNat) := by
    rw [ByteArray.size_append, fixed_size, eight_size]
    exact atN
  change ByteSpan out base ((fixedHeader ++ eight m.toNat) ++ eight n.toNat)
  exact (fixedAt.append mWord).append nWord

end Crypto.Kzg.CellChallenge.ARM64
