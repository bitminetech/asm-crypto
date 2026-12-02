import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

namespace Crypto.AES128CTR

abbrev Words := Fin 8 → BitVec 64

def swapWithin (word mask : BitVec 64) (distance : Nat) : BitVec 64 :=
  let delta := (word ^^^ (word >>> distance)) &&& mask
  word ^^^ delta ^^^ (delta <<< distance)

def transposeBits (word : BitVec 64) : BitVec 64 :=
  let pairs := swapWithin word 0x00AA00AA00AA00AA#64 7
  let fours := swapWithin pairs 0x0000CCCC0000CCCC#64 14
  swapWithin fours 0x00000000F0F0F0F0#64 28

def swapWords (words : Words) (left right : Fin 8) (mask : BitVec 64) (distance : Nat) : Words :=
  let a := words left
  let b := words right
  let delta := (b ^^^ (a >>> distance)) &&& mask
  fun i => if i = left then a ^^^ (delta <<< distance) else if i = right then b ^^^ delta else words i

structure WordSwap where
  left : Fin 8
  right : Fin 8
  mask : BitVec 64
  distance : Nat
  deriving DecidableEq

def byteSwaps : List WordSwap :=
  [⟨0, 4, 0x00000000FFFFFFFF#64, 32⟩, ⟨1, 5, 0x00000000FFFFFFFF#64, 32⟩,
   ⟨2, 6, 0x00000000FFFFFFFF#64, 32⟩, ⟨3, 7, 0x00000000FFFFFFFF#64, 32⟩,
   ⟨0, 2, 0x0000FFFF0000FFFF#64, 16⟩, ⟨1, 3, 0x0000FFFF0000FFFF#64, 16⟩,
   ⟨4, 6, 0x0000FFFF0000FFFF#64, 16⟩, ⟨5, 7, 0x0000FFFF0000FFFF#64, 16⟩,
   ⟨0, 1, 0x00FF00FF00FF00FF#64, 8⟩, ⟨2, 3, 0x00FF00FF00FF00FF#64, 8⟩,
   ⟨4, 5, 0x00FF00FF00FF00FF#64, 8⟩, ⟨6, 7, 0x00FF00FF00FF00FF#64, 8⟩]

def WordSwap.transform (swap : WordSwap) (words : Words) : Words :=
  swapWords words swap.left swap.right swap.mask swap.distance

def transposeBytes (words : Words) : Words :=
  byteSwaps.foldl (fun input swap => swap.transform input) words

def bitslice (words : Words) : Words :=
  transposeBytes (fun i => transposeBits (words i))

def unbitslice (planes : Words) : Words :=
  fun i => transposeBits (transposeBytes planes i)

private def swappedBit (mask : BitVec 64) (distance i : Nat) : Nat :=
  if mask.getLsbD i then distance + i
  else if distance ≤ i ∧ mask.getLsbD (i - distance) then i - distance else i

private def swapBitValid (mask : BitVec 64) (distance : Nat) (i : Fin 64) : Prop :=
  swappedBit mask distance i.val < 64 ∧
    (mask.getLsbD i.val = true → distance ≤ i.val → mask.getLsbD (i.val - distance) = false)

private theorem swapWithin_bit (word mask : BitVec 64) (distance : Nat) (i : Fin 64)
    (valid : swapBitValid mask distance i) :
    (swapWithin word mask distance).getLsbD i.val = word.getLsbD (swappedBit mask distance i.val) := by
  have inside : i.val < 64 := i.isLt
  simp only [swapWithin, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, inside, decide_true, Bool.true_and]
  have cancel (x y : Bool) : (x ^^ (x ^^ y)) = y := by cases x <;> cases y <;> rfl
  have toggle (x y : Bool) : (x ^^ (y ^^ x)) = y := by cases x <;> cases y <;> rfl
  by_cases before : i.val < distance
  · have beyond : ¬ distance ≤ i.val := by omega
    cases direct : mask.getLsbD i.val <;>
      simp [-BitVec.getLsbD_eq_getElem, swappedBit, before, beyond, direct, cancel]
  · have after : distance ≤ i.val := by omega
    have index : distance + (i.val - distance) = i.val := by omega
    cases direct : mask.getLsbD i.val
    · cases other : mask.getLsbD (i.val - distance) <;>
        simp [-BitVec.getLsbD_eq_getElem, swappedBit, before, after, direct, other, index, toggle]
    · have other := valid.2 direct after
      simp [-BitVec.getLsbD_eq_getElem, swappedBit, before, direct, other, index, cancel]

private theorem bitSwap_valid :
    (∀ i : Fin 64, swapBitValid 0x00AA00AA00AA00AA#64 7 i) ∧
    (∀ i : Fin 64, swapBitValid 0x0000CCCC0000CCCC#64 14 i) ∧
    (∀ i : Fin 64, swapBitValid 0x00000000F0F0F0F0#64 28 i) := by
  unfold swapBitValid swappedBit
  decide +kernel

theorem transposeBits_at (word : BitVec 64) (byte bit : Fin 8) :
    (transposeBits word).getLsbD (8 * byte.val + bit.val) =
      word.getLsbD (8 * bit.val + byte.val) := by
  let index : Fin 64 := ⟨8 * byte.val + bit.val, by have := byte.isLt; have := bit.isLt; omega⟩
  let after28 : Fin 64 := ⟨swappedBit 0x00000000F0F0F0F0#64 28 index.val, (bitSwap_valid.2.2 index).1⟩
  let after14 : Fin 64 := ⟨swappedBit 0x0000CCCC0000CCCC#64 14 after28.val, (bitSwap_valid.2.1 after28).1⟩
  unfold transposeBits
  rw [swapWithin_bit _ _ _ index (bitSwap_valid.2.2 index),
    swapWithin_bit _ _ _ after28 (bitSwap_valid.2.1 after28),
    swapWithin_bit _ _ _ after14 (bitSwap_valid.1 after14)]
  apply congrArg word.getLsbD
  change swappedBit 0x00AA00AA00AA00AA#64 7
    (swappedBit 0x0000CCCC0000CCCC#64 14 (swappedBit 0x00000000F0F0F0F0#64 28 (8 * byte.val + bit.val))) = _
  fin_cases byte <;> fin_cases bit <;> decide +kernel

private abbrev Position := Fin 8 × Fin 64

private def WordSwap.source (swap : WordSwap) (p : Position) : Position :=
  if p.1 = swap.left ∧ swap.distance ≤ p.2.val ∧ swap.mask.getLsbD (p.2.val - swap.distance) then
    (swap.right, ⟨p.2.val - swap.distance, by have := p.2.isLt; omega⟩)
  else if p.1 = swap.right ∧ swap.mask.getLsbD p.2.val then
    (swap.left, Fin.ofNat 64 (swap.distance + p.2.val))
  else p

private def WordSwap.valid (swap : WordSwap) : Prop :=
  swap.left ≠ swap.right ∧ ∀ i : Fin 64, swap.mask.getLsbD i.val = true → swap.distance + i.val < 64

private theorem WordSwap.transform_bit (swap : WordSwap) (words : Words) (p : Position)
    (valid : swap.valid) :
    (swap.transform words p.1).getLsbD p.2.val =
      (words (swap.source p).1).getLsbD (swap.source p).2.val := by
  obtain ⟨word, bit⟩ := p
  have inside := bit.isLt
  have cancel (x y : Bool) : (x ^^ (x ^^ y)) = y := by cases x <;> cases y <;> rfl
  by_cases left : word = swap.left
  · subst word
    by_cases before : bit.val < swap.distance
    · have beyond : ¬ swap.distance ≤ bit.val := by omega
      simp [-BitVec.getLsbD_eq_getElem, WordSwap.transform, WordSwap.source, swapWords, before, beyond,
        valid.1, BitVec.getLsbD_shiftLeft]
    · have after : swap.distance ≤ bit.val := by omega
      have index : swap.distance + (bit.val - swap.distance) = bit.val := by omega
      cases selected : swap.mask.getLsbD (bit.val - swap.distance) <;>
        simp [-BitVec.getLsbD_eq_getElem, WordSwap.transform, WordSwap.source, swapWords, before, after, valid.1, selected, index,
          BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
          inside, cancel, Bool.xor_comm]
  · by_cases right : word = swap.right
    · subst word
      cases selected : swap.mask.getLsbD bit.val
      · simp [-BitVec.getLsbD_eq_getElem, WordSwap.transform, WordSwap.source, swapWords, left, selected, BitVec.getLsbD_and]
      · have fits := valid.2 bit selected
        simp [-BitVec.getLsbD_eq_getElem, WordSwap.transform, WordSwap.source, swapWords, left, selected,
          BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
          Nat.mod_eq_of_lt fits, Fin.ofNat, cancel]
    · simp [WordSwap.transform, WordSwap.source, swapWords, left, right]

private def sourceOfSwaps : List WordSwap → Position → Position
  | [], p => p
  | swap :: remaining, p => swap.source (sourceOfSwaps remaining p)

private theorem swapSequence_bit (swaps : List WordSwap) (words : Words) (p : Position)
    (valid : ∀ swap ∈ swaps, swap.valid) :
    (swaps.foldl (fun input swap => swap.transform input) words p.1).getLsbD p.2.val =
      (words (sourceOfSwaps swaps p).1).getLsbD (sourceOfSwaps swaps p).2.val := by
  induction swaps generalizing words with
  | nil => rfl
  | cons swap rest ih =>
    simp only [List.foldl_cons, sourceOfSwaps]
    rw [ih (swap.transform words) (fun s hs => valid s (List.mem_cons_of_mem _ hs))]
    exact swap.transform_bit words _ (valid _ List.mem_cons_self)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem byteSwaps_valid : ∀ swap ∈ byteSwaps, swap.valid := by
  have checks : byteSwaps.all (fun s => decide (s.left ≠ s.right ∧
      ∀ i : Fin 64, s.mask.getLsbD i.val = true → s.distance + i.val < 64)) = true := by decide +kernel
  intro swap inside
  unfold WordSwap.valid
  exact of_decide_eq_true (List.all_eq_true.mp checks swap inside)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem transposeByteSource : ∀ word byte bit : Fin 8,
    sourceOfSwaps byteSwaps (word, ⟨8 * byte.val + bit.val, by have := byte.isLt; have := bit.isLt; omega⟩) =
      (byte, ⟨8 * word.val + bit.val, by have := word.isLt; have := bit.isLt; omega⟩) := by
  decide +kernel

theorem transposeBytes_at (words : Words) (word byte : Fin 8) :
    (transposeBytes words word).extractLsb' (8 * byte.val) 8 =
      (words byte).extractLsb' (8 * word.val) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp only [BitVec.getLsbD_extractLsb', inside, decide_true, Bool.true_and]
  rw [transposeBytes,
    swapSequence_bit byteSwaps words (word, ⟨8 * byte.val + i, by have := byte.isLt; omega⟩) byteSwaps_valid,
    transposeByteSource word byte ⟨i, inside⟩]

theorem transposeBytes_bit (words : Words) (word byte bit : Fin 8) :
    (transposeBytes words word).getLsbD (8 * byte.val + bit.val) =
      (words byte).getLsbD (8 * word.val + bit.val) := by
  have same := congrArg (fun b : BitVec 8 => b.getLsbD bit.val) (transposeBytes_at words word byte)
  simp only [BitVec.getLsbD_extractLsb', bit.isLt, decide_true, Bool.true_and] at same
  simpa only [Nat.add_comm] using same

theorem bitslice_at (words : Words) (plane group byte : Fin 8) :
    (bitslice words plane).getLsbD (8 * group.val + byte.val) =
      (words group).getLsbD (8 * byte.val + plane.val) := by
  rw [bitslice, transposeBytes_bit]
  exact transposeBits_at _ _ _

theorem unbitslice_at (planes : Words) (group byte plane : Fin 8) :
    (unbitslice planes group).getLsbD (8 * byte.val + plane.val) =
      (planes plane).getLsbD (8 * group.val + byte.val) := by
  rw [unbitslice, transposeBits_at, transposeBytes_bit]

theorem unbitslice_bitslice (words : Words) : unbitslice (bitslice words) = words := by
  funext group
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let byte : Fin 8 := ⟨j / 8, by omega⟩
  let plane : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have address : 8 * byte.val + plane.val = j := by dsimp only [byte, plane]; omega
  rw [← address, unbitslice_at _ group byte plane, bitslice_at]

end Crypto.AES128CTR
