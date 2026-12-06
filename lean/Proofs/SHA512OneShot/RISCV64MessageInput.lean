import Proofs.SHA512OneShot.RISCV64CompressorResult
import Proofs.SHA512OneShot.RISCV64UpdateControl

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (blockAt messageBlocks messageBlocks_length)
open Crypto.SHA512Block.RISCV64 (inputBytes messageWord wordOffset)
open EthLib.Base.ByteOrder (ofBE)

def MessageBytes (m : Memory) (p : Addr) (message : Array UInt8) : Prop :=
  ∀ i, ∀ bound : i < message.size, UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i)) = message[i]

theorem inputBytes_length (m : Memory) (a : Addr) (n : Nat) : (inputBytes m a n).length = n := by
  induction n generalizing a <;> simp [inputBytes, *]

private theorem octetsFrom (m : Memory) (p : Addr) (message : Array UInt8) (bytes : MessageBytes m p message)
    (offset count : Nat) (fits : offset + count ≤ message.size) :
    inputBytes m (p + BitVec.ofNat 64 offset) count =
      (List.range count).map (fun j => message[offset + j]!) := by
  have pointwise (a : Addr) (n : Nat) (j : Nat) (bound : j < (inputBytes m a n).length) :
      (inputBytes m a n)[j] = UInt8.ofBitVec (m.read8 (a + BitVec.ofNat 64 j)) := by
    induction n generalizing a j with
    | zero => simp [inputBytes] at bound
    | succ n ih =>
      cases j with
      | zero => simp [inputBytes]
      | succ j =>
        change (inputBytes m (a + 1#64) n)[j]'(by simpa [inputBytes] using bound) = _
        rw [ih, BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add,
          Nat.add_comm 1]
  apply List.ext_getElem
  · simp [inputBytes_length]
  · intro j hleft hright
    have bound : j < count := by simpa only [inputBytes_length] using hleft
    have located : offset + j < message.size := by omega
    rw [pointwise _ _ j hleft, BitVec.add_assoc, ← BitVec.ofNat_add, bytes _ located,
      List.getElem_map, List.getElem_range]
    simp only [getElem!_pos message (offset + j) located]

theorem blockWords (m : Memory) (p : Addr) (message : Array UInt8) (offset : Nat)
    (fits : offset + 128 ≤ message.size)
    (contents : ∀ j < 128, UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 j)) = message[offset + j]!)
    (i : Fin 16) : messageWord m p i.val = (blockAt message offset).get i := by
  let piece := message.extract offset (offset + 128)
  have size : piece.size = 128 := by
    simp [piece, Array.size_extract, Nat.min_eq_left fits]
  have bytes : MessageBytes m p piece := by
    intro j bound
    have used : j < 128 := by rwa [size] at bound
    have inside : offset + j < message.size := by omega
    rw [contents j used, getElem!_pos message _ inside]
    exact (Array.getElem_extract bound).symm
  change _ = (blockAt message offset)[i.val]
  rw [messageWord, blockAt, Vector.getElem_ofFn, wordOffset,
    octetsFrom m p piece bytes (8 * i.val) 8 (by rw [size]; have := i.isLt; omega)]
  congr 2
  apply List.map_congr_left
  intro j member
  have bound : 8 * i.val + j < piece.size := by
    rw [size]
    have := i.isLt
    simp only [List.mem_range] at member
    omega
  have within : offset + 8 * i.val + j < message.size := by
    have := i.isLt
    simp only [List.mem_range] at member
    omega
  rw [getElem!_pos piece _ bound, getElem!_pos message _ within]
  refine (Array.getElem_extract bound).trans ?_
  congr 1
  simp only [Fin.val_mk, Nat.add_assoc]

theorem messageWords (m : Memory) (p : Addr) (message : Array UInt8) (bytes : MessageBytes m p message)
    (i : Fin (messageBlocks message).length) (j : Fin 16) :
    messageWord m (p + BitVec.ofNat 64 (128 * i.val)) j.val = ((messageBlocks message).get i).get j := by
  have bound : i.val < message.size / 128 := by simpa only [messageBlocks_length] using i.isLt
  have existsBlock : (messageBlocks message).get i = blockAt message (i.val * 128) := by
    simp [messageBlocks, List.get_eq_getElem]
  rw [existsBlock]
  change _ = (blockAt message (i.val * 128))[j.val]
  rw [blockAt, Vector.getElem_ofFn]
  have extent : 128 * i.val + 8 * j.val + 8 ≤ message.size := by have := j.isLt; omega
  rw [messageWord, wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add, octetsFrom m p message bytes _ _ extent,
    Nat.mul_comm 128 i.val]

/-- The native block count and copied tail split exactly the admitted descriptor length. -/
theorem fullBlocks (message : ByteList) (fit : message.bytes.size < 2 ^ 64) :
    (BitVec.ofNat 64 message.bytes.size >>> 7) = BitVec.ofNat 64 (messageBlocks message.bytes.data).length := by
  apply BitVec.eq_of_toNat_eq
  rw [messageBlocks_length, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit, Nat.shiftRight_eq_div_pow]
  change message.bytes.size / 128 = (message.bytes.size / 128) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : message.bytes.size / 128 < 2 ^ 64)]

theorem fullBytes (count : BitVec 64) : ((count >>> 7) <<< 7).toNat = count.toNat / 128 * 128 := by
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have fit := count.isLt
  exact Nat.mod_eq_of_lt (by omega)

end Crypto.SHA512OneShot.RISCV64
