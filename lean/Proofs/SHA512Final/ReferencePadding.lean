import Reference.SHA512Final
import Reference.SHA512PaddingLayout
import Proofs.SHA512OneShot.PaddingOctets

namespace Crypto.SHA512Final

open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock finalBlockCount remainder)
open Crypto.Reference.SHA512Final (Input digestState padding_eq_whole)

private def prefixSize (input : Input) := input.count.toNat / 128 * 128

/-- A prefixed array used only to apply the existing FIPS padding lemmas.
The bytes before the live tail do not participate in the final blocks. -/
def paddingWitness (input : Input) : Array UInt8 :=
  Array.replicate (prefixSize input) 0 ++ input.tail.toArray

theorem paddingWitness_size (input : Input) :
    (paddingWitness input).size = input.count.toNat := by
  simp only [paddingWitness, Array.size_append, Array.size_replicate, Vector.size_toArray, prefixSize]
  have units := Nat.mod_add_div input.count.toNat 128
  rw [Nat.mul_comm (input.count.toNat / 128), Nat.add_comm]
  exact units

theorem paddingWitness_tail (input : Input) (j : Nat) (fit : j < input.count.toNat % 128) :
    (paddingWitness input)[(paddingWitness input).size / 128 * 128 + j]! =
      (input.tail.get ⟨j, fit⟩) := by
  rw [paddingWitness_size]
  let start := prefixSize input
  let padded := paddingWitness input
  have within : start + j < padded.size := by
    rw [show padded.size = input.count.toNat from paddingWitness_size input]
    have units := Nat.mod_add_div input.count.toNat 128
    dsimp [start, prefixSize]
    rw [Nat.mul_comm (input.count.toNat / 128)]
    omega
  change padded[start + j]! = _
  rw [getElem!_pos padded (start + j) within]
  change (Array.replicate start (0 : UInt8) ++ input.tail.toArray)[start + j]'within = _
  rw [Array.getElem_append_right (by simp : (Array.replicate start (0 : UInt8)).size ≤ start + j)]
  simp only [Array.size_replicate, Nat.add_sub_cancel_left, Vector.getElem_toArray, Vector.get]
  rfl

theorem paddingWitness_remainder (input : Input) :
    remainder (paddingWitness input) = input.tail.toArray := by
  let witness := paddingWitness input
  have count := paddingWitness_size input
  have size : (remainder witness).size = input.tail.toArray.size := by
    rw [Crypto.Reference.SHA512Digest.remainder_size, count, Vector.size_toArray]
  apply Array.ext size
  intro j h₁ h₂
  have within : j < input.count.toNat % 128 := by simpa only [Vector.size_toArray] using h₂
  have tail := paddingWitness_tail input j within
  have read : (remainder witness)[j] = witness[witness.size / 128 * 128 + j]! := by
    unfold remainder
    rw [Array.getElem_extract, getElem!_pos]
  exact read.trans tail

theorem digestState_witness (input : Input) :
    digestState input =
      compress (lastPadBlock (paddingWitness input))
        (if input.count.toNat % 128 < 112 then input.chain
          else compress (firstPadBlock (paddingWitness input)) input.chain) := by
  let w := paddingWitness input
  have pad := padding_eq_whole input w (paddingWitness_size input).symm (paddingWitness_remainder input).symm
  have blocks : Crypto.Reference.SHA512Final.finalBlocks input = Crypto.Reference.SHA512Digest.finalBlocks w := by
    simp only [Crypto.Reference.SHA512Final.finalBlocks, Crypto.Reference.SHA512Blocks.readBlocks, pad,
      ← paddingWitness_size input, Crypto.Reference.SHA512Digest.finalBlocks, Nat.mul_comm 128]
    rfl
  unfold digestState Crypto.Reference.SHA512Blocks.compressBlocks
  rw [blocks, Crypto.Reference.SHA512Digest.finalBlocks_shape]
  have count : w.size = input.count.toNat := paddingWitness_size input
  rw [count]
  split <;> rfl

theorem blockFromBytes_congr {a b : Arm64.Memory} (p : Crypto.Reference.SHA512Block.Word)
    (same : ∀ i < 128, a.read8 (p + BitVec.ofNat 64 i) = b.read8 (p + BitVec.ofNat 64 i)) :
    Crypto.SHA512OneShot.blockFromBytes a p = Crypto.SHA512OneShot.blockFromBytes b p := by
  unfold Crypto.SHA512OneShot.blockFromBytes
  apply Vector.ext
  intro i fit
  simp only [Vector.getElem_ofFn]
  congr 2
  unfold Crypto.SHA512Block.wellOrderedBytes
  apply List.map_congr_left
  intro j hj
  have byte : j < 8 := List.mem_range.mp hj
  simp only [Crypto.SHA512Block.RISCV64.wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg UInt8.ofBitVec (same (8 * i + j) (by omega))

theorem stateHashGap (state : BitVec 64) (i : Nat) (lo : 64 ≤ i) (hi : i < 200) :
    64 ≤ (state + BitVec.ofNat 64 i - state).toNat := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact lo

theorem stateCountGap (state : BitVec 64) (j : Fin 8) :
    128 ≤ (state + BitVec.ofNat 64 (64 + j.val) - (state + 72#64)).toNat := by
  have h (addr off : BitVec 64) : addr + off - (addr + 72#64) = off - 72#64 := by bv_omega
  rw [h]
  exact (show ∀ j : Fin 8, 128 ≤ (BitVec.ofNat 64 (64 + j.val) - 72#64).toNat by decide +kernel) j

end Crypto.SHA512Final
