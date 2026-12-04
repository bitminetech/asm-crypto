import Proofs.AES128GHASH.RISCV64.FullBlocks
import Reference.AES128GHASH

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Memory Addr)
open EthLib.Base.ByteOrder (ofBE)

def message (m : Memory) (p : Addr) (length : Nat) : ByteArray :=
  ⟨((List.range length).map fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i))).toArray⟩

theorem message_size (m : Memory) (p : Addr) (length : Nat) : (message m p length).size = length := by
  simp [message]

theorem message_byte (m : Memory) (p : Addr) (length i : Nat) (inside : i < (message m p length).size) :
    (message m p length)[i] = UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i)) := by
  simp [message]

private theorem packed_words (m : Memory) (p : Addr) (off : Nat) :
    octets m (p + BitVec.ofNat 64 off) 8 ++ octets m (p + BitVec.ofNat 64 off + 8#64) 8 =
      (List.range 16).map (fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 (off + i)))) := by
  apply List.ext_getElem
  · simp [octets]
  intro i hi hj
  have below : i < 16 := by simpa [octets] using hi
  by_cases high : i < 8
  · rw [List.getElem_append_left (by simpa [octets] using high)]
    simp only [octets, List.getElem_map, List.getElem_range, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have len : (octets m (p + BitVec.ofNat 64 off) 8).length = 8 := by simp [octets]
    have lower : (octets m (p + BitVec.ofNat 64 off) 8).length ≤ i := by rw [len]; omega
    rw [List.getElem_append_right lower]
    simp only [octets, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    have relative : off + 8 + (i - 8) = off + i := by omega
    have addresses : p + BitVec.ofNat 64 off + 8#64 + BitVec.ofNat 64 (i - 8) =
        p + BitVec.ofNat 64 (off + i) := by
      change p + BitVec.ofNat 64 off + BitVec.ofNat 64 8 + BitVec.ofNat 64 (i - 8) = _
      calc
        _ = p + BitVec.ofNat 64 (off + 8 + (i - 8)) := by
          simp only [BitVec.ofNat_add, BitVec.add_assoc]
        _ = _ := by rw [relative]
    exact congrArg (fun a => UInt8.ofBitVec (m.read8 a)) addresses

theorem read_full_block (m : Memory) (p : Addr) (length i : Nat) (fit : 16 * (i + 1) ≤ length) :
    (fullWords m (p + BitVec.ofNat 64 (16 * i))).pack =
      ethPaddedBlock (message m p length) (16 * i) := by
  unfold fullWords Limbs.pack ethPaddedBlock
  rw [← eth_two_limbs _ _ (by simp [octets]) (by simp [octets]), packed_words]
  unfold paddedBytes
  congr 2
  apply List.ext_getElem
  · simp
  intro j hj hk
  have jFit : j < 16 := by simpa using hj
  have inside : 16 * i + j < (message m p length).size := by rw [message_size]; omega
  simp only [List.getElem_map, List.getElem_range]
  rw [getElem?_pos (message m p length) (16 * i + j) inside, Option.getD_some, message_byte]

theorem full_reference (m : Memory) (p : Addr) (length : Nat) (y h : Block) (n : Nat)
    (inside : 16 * n ≤ length) :
    fullBlocksValue m p y h n =
      (List.range n).foldl (fun sum i => mul (sum ^^^ ethPaddedBlock (message m p length) (16 * i)) h) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullBlocksValue, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      read_full_block m p length n inside]

theorem update_reference_split (m : Memory) (p : Addr) (length : Nat) (y h : Block) :
    let n := length / 16
    let rem := length % 16
    let accumulated := fullBlocksValue m p y h n
    ethUpdate y h (message m p length) =
      if rem = 0 then accumulated
      else mul (accumulated ^^^ ethPaddedBlock (message m p length) (16 * n)) h := by
  dsimp only
  let n := length / 16
  have fits : 16 * n ≤ length := by dsimp [n]; omega
  have chunks : (length + 15) / 16 = n + if length % 16 = 0 then 0 else 1 := by
    dsimp [n]
    split <;> omega
  change ethUpdate y h (message m p length) = if length % 16 = 0 then _ else _
  unfold ethUpdate
  rw [message_size, chunks, full_reference m p length y h n fits]
  by_cases empty : length % 16 = 0
  · simp [empty]
  · simp [empty, List.range_succ, List.foldl_append] <;> rfl

#print axioms update_reference_split
#print axioms full_reference
end AES128GHASH.RV64
