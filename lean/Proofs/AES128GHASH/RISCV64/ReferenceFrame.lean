import Proofs.AES128GHASH.RISCV64.Message
import Proofs.AES128GHASH.RISCV64.TailCycle

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr Memory CPU)
open Crypto.ARM64.Imported (read8_of_cell)

theorem read_word_source_agreement (base : Addr) {left right : Memory}
    (same : ∀ i < 16, left.cells (base + BitVec.ofNat 64 i) = right.cells (base + BitVec.ofNat 64 i)) :
    fullWords left base = fullWords right base := by
  have bytes (off : Nat) (fit : off + 8 ≤ 16) :
      octets left (base + BitVec.ofNat 64 off) 8 =
        octets right (base + BitVec.ofNat 64 off) 8 := by
    unfold octets
    apply List.map_congr_left
    intro i inside
    have iFit := List.mem_range.mp inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (same _ (by omega)))
  have high : octets left base 8 = octets right base 8 := by
    simpa using bytes 0 (by decide)
  have low : octets left (base + 8#64) 8 = octets right (base + 8#64) 8 :=
    bytes 8 (by decide)
  simp only [fullWords, high, low]

private theorem padded_join (s : CPU) (rem : Nat) :
    paddedSource s 0 rem ++ paddedSource s 8 rem =
      (List.range 16).map (fun i =>
        if i < rem then UInt8.ofBitVec (s.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i)) else 0) := by
  apply List.ext_getElem
  · simp [paddedSource]
  intro i hi hj
  have below : i < 16 := by simpa [paddedSource] using hi
  by_cases high : i < 8
  · rw [List.getElem_append_left (by simpa [paddedSource] using high)]
    simp only [paddedSource, List.getElem_map, List.getElem_range, Nat.zero_add]
  · have lower : (paddedSource s 0 rem).length ≤ i := by simp [paddedSource]; omega
    rw [List.getElem_append_right lower]
    simp only [paddedSource, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [show 8 + (i - 8) = i by omega]

theorem tail_reference (m : Memory) (p : Addr) (length n rem : Nat) (balance : length = 16 * n + rem)
    (s : CPU) (same : ∀ i < rem, s.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i) =
      m.read8 (p + BitVec.ofNat 64 (16 * n + i))) :
    (paddedBlock s rem).pack = ethPaddedBlock (message m p length) (16 * n) := by
  unfold paddedBlock Limbs.pack ethPaddedBlock
  rw [← eth_two_limbs _ _ (by simp [paddedSource]) (by simp [paddedSource]), padded_join]
  unfold paddedBytes
  congr 2
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.getElem_map, List.getElem_range]
  by_cases present : i < rem
  · have read : 16 * n + i < (message m p length).size := by rw [message_size, balance]; omega
    have existsByte : (message m p length)[16 * n + i]? = some (message m p length)[16 * n + i] :=
      getElem?_pos (message m p length) (16 * n + i) read
    rw [if_pos present, existsByte, Option.getD_some, message_byte, same i present]
  · have outside : ¬16 * n + i < (message m p length).size := by rw [message_size, balance]; omega
    have absent : (message m p length)[16 * n + i]? = none := getElem?_neg (message m p length) _ outside
    rw [if_neg present, absent]
    rfl

#print axioms tail_reference
end AES128GHASH.RV64
