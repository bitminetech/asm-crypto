import Proofs.SHA512Block.SeedPadding
import Reference.SHA512Digest

namespace Crypto.SHA512Blocks

open Crypto.SHA512Block (paddedSeed blockFromBytes seedBlock_bytes)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.Reference.SHA512Digest (messageBlocks finalBlocks blockAt paddedRemainder remainder finalBlockCount)
open EthLib.Base.ByteOrder (toBE)

private def seedSuffix : Array UInt8 :=
  #[0x80] ++ Array.replicate 79 0 ++ (toBE 16 256).toArray

private theorem seedSuffixByte (i : Fin 96) :
    seedSuffix[i.val]! = (if i.val = 0 then 0x80 else if i.val = 94 then 1 else 0) := by
  revert i
  decide +kernel

private def seedOctet (seed : Vector UInt8 32) (j : Fin 128) : UInt8 :=
  if j.val < 32 then seed[j.val]! else if j.val = 32 then 0x80 else if j.val = 126 then 1 else 0

private theorem byteOfVector {n : Nat} (f : Fin n → UInt8) (i : Nat) (h : i < n) :
    (Vector.ofFn f).toArray[i]'(by simpa only [Vector.size_toArray] using h) = f ⟨i,h⟩ :=
  Vector.getElem_ofFn (f := f) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem seedPadded (seed : Vector UInt8 32) :
    (paddedSeed seed).toArray = seed.toArray ++ seedSuffix := by
  apply Array.ext
  · simp [seedSuffix]
  · intro i inside other
    have within : i < 128 := by simpa only [Vector.size_toArray] using inside
    refine (byteOfVector (seedOctet seed) i within).trans ?_
    simp only [seedOctet]
    by_cases data : i < 32
    · have fit : i < seed.toArray.size := by simpa only [Vector.size_toArray] using data
      rw [Array.getElem_append_left fit]
      rw [if_pos data, getElem!_pos seed i data]
      rfl
    · have left : seed.toArray.size ≤ i := by simpa only [Vector.size_toArray] using Nat.le_of_not_gt data
      rw [Array.getElem_append_right left]
      let j := i - seed.toArray.size
      have offset : j = i - 32 := by
        change i - seed.toArray.size = i - 32
        rw [Vector.size_toArray]
      have whereAt : j < 96 := by rw [offset]; omega
      have suffix := seedSuffixByte ⟨j, whereAt⟩
      have fit : j < seedSuffix.size := by simpa [seedSuffix] using whereAt
      have value := (getElem!_pos seedSuffix j fit).symm.trans suffix
      change _ = seedSuffix[j]'fit
      rw [value]
      simp only [show (⟨j, whereAt⟩ : Fin 96).val = j from rfl, offset]
      rw [if_neg data]
      by_cases first : i = 32
      · subst i
        rfl
      · have nonzero : i - 32 ≠ 0 := by omega
        rw [if_neg first, if_neg nonzero]
        by_cases mark : i = 126
        · subst i
          rfl
        · rw [if_neg mark, if_neg (show i - 32 ≠ 94 by omega)]

private theorem seedFipsPad (seed : Vector UInt8 32) :
    paddedRemainder seed.toArray = (paddedSeed seed).toArray := by
  have tail : remainder seed.toArray = seed.toArray := by
    simp [remainder, Vector.size_toArray]
  have off : finalBlockCount seed.toArray.size = 1 := by simp [Vector.size_toArray, finalBlockCount]
  rw [paddedRemainder, tail, off, Vector.size_toArray, seedPadded, seedSuffix]
  simp only [Array.append_assoc]

private theorem blockAtZero (bytes : Vector UInt8 128) : blockAt bytes.toArray 0 = blockFromBytes bytes := by
  apply Vector.ext
  intro i hi
  simp only [blockAt, blockFromBytes, Vector.getElem_ofFn, Nat.zero_add]
  congr 2
  apply List.map_congr_left
  intro j member
  have inside : 8 * i + j < 128 := by have := List.mem_range.mp member; omega
  have arrayInside : 8 * i + j < bytes.toArray.size := by simpa only [Vector.size_toArray] using inside
  exact (getElem!_pos bytes.toArray (8 * i + j) arrayInside).trans
    (getElem!_pos bytes (8 * i + j) inside).symm

private theorem seedBlockAt (seed : Vector UInt8 32) :
    blockAt (paddedRemainder seed.toArray) 0 = Crypto.Reference.SHA512Block.seedBlock seed :=
  (congrArg (fun bytes => blockAt bytes 0) (seedFipsPad seed)).trans
    ((blockAtZero (paddedSeed seed)).trans (seedBlock_bytes seed))

theorem seedDigestAgreement (seed : Vector UInt8 32) :
    Crypto.Reference.SHA512Digest.hash seed.toArray = hashSeed seed := by
  have noBlocks : messageBlocks seed.toArray = [] := by simp [messageBlocks, Vector.size_toArray]
  have oneBlock : finalBlocks seed.toArray = [blockAt (paddedRemainder seed.toArray) 0] := by
    simp [finalBlocks, finalBlockCount, Vector.size_toArray]
  rw [Crypto.Reference.SHA512Digest.hash, noBlocks, oneBlock, seedBlockAt]
  rfl

end Crypto.SHA512Blocks
